import IndexedRing.Exchange

/-! Standard finite functional-component data. The intended bridge from the
    previous Ring paper is to choose its actual unique cycle and ordinary
    transient depth. We make that presentation explicit, rather than assert a
    global theorem about arbitrary disconnected functions without proving the
    decomposition. All orbit facts used below are stated in ComponentData. -/
namespace IndexedRing
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

structure ComponentData (f : V → V) where
  depth : V → ℕ
  height : ℕ
  period : ℕ
  period_pos : 0 < period
  height_bound : ∀ v, depth v ≤ height
  depth_step : ∀ v, depth (f v) = depth v - 1
  lap_return : ∀ v, depth v = 0 → iter f v period = v
  lap_covers : ∀ a b, depth a = 0 → depth b = 0 →
    ∃ i : Fin period, iter f a i.val = b
  lap_distinct : ∀ a (i j : Fin period), depth a = 0 →
    iter f a i.val = iter f a j.val → i = j

variable {f : V → V}

theorem depth_iter (C : ComponentData f) (s : V) (k : ℕ) :
    C.depth (iter f s k) = C.depth s - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iter_succ, C.depth_step, ih]; omega

/-- Distance to the prescribed cycle, followed by at most one lap.
    The positive return distance matters when the endpoint is already the target. -/
theorem reach_cycle_positive (C : ComponentData f) (a b : V) (hb : C.depth b = 0) :
    ∃ j, 0 < j ∧ j ≤ max C.period (C.depth a + C.period - 1) ∧ iter f a j = b := by
  let c := iter f a (C.depth a)
  have hc : C.depth c = 0 := by simp [c, depth_iter]
  obtain ⟨idx, he⟩ := C.lap_covers c b hc hb
  let i : ℕ := idx.val
  have hi : i < C.period := idx.isLt
  have he' : iter f a (C.depth a+i) = b := by rw [iter_add]; exact he
  by_cases hz : C.depth a+i = 0
  · have hda : C.depth a = 0 := by omega
    have hii : i = 0 := by omega
    have hab : a = b := by simpa [hda, hii] using he'
    exact ⟨C.period, C.period_pos, le_max_left _ _, (C.lap_return a hda).trans hab⟩
  · refine ⟨C.depth a+i, by omega, ?_, he'⟩
    have hle : C.depth a+i ≤ C.depth a+C.period-1 := by omega
    exact hle.trans (le_max_right _ _)

def cycleBit (C : ComponentData f) (v : V) : ℕ := if C.depth v = 0 then 1 else 0

theorem cycle_visits (C : ComponentData f) (s v : V) (hs : C.depth s = 0) :
    visits f s C.period v = cycleBit C v := by
  by_cases hv : C.depth v = 0
  · obtain ⟨i, he⟩ := C.lap_covers s v hs hv
    have hh := visits_unique f s v C.period i.val i.isLt he (fun j hj hjv =>
      congrArg Fin.val (C.lap_distinct s ⟨j,hj⟩ i hs (hjv.trans he.symm)))
    simpa [cycleBit, hv] using hh
  · have hz : visits f s C.period v = 0 := by
      by_contra hne
      have hpos : 0 < visits f s C.period v := by omega
      obtain ⟨i, _, hi⟩ := (visits_pos_iff f s C.period v).mp hpos
      have hh := depth_iter C s i
      rw [hs, hi] at hh
      exact hv (by simpa using hh)
    simpa [cycleBit, hv] using hz

theorem cycle_visits_mul (C : ComponentData f) (s v : V) (hs : C.depth s = 0) (k : ℕ) :
    visits f s (k*C.period) v = k * cycleBit C v := by
  induction k with
  | zero => simp [visits]
  | succ k ih =>
    have hcyc : C.depth (iter f s (k*C.period)) = 0 := by simp [depth_iter, hs]
    rw [Nat.succ_mul k C.period]
    change walkSum f (hit v) s (k*C.period+C.period) = (k+1)*cycleBit C v
    rw [walk_add f (hit v) s (k*C.period) C.period]
    change visits f s (k*C.period) v + visits f (iter f s (k*C.period)) C.period v = _
    rw [ih, cycle_visits C _ _ hcyc, Nat.succ_mul k (cycleBit C v)]

def HorizonOK (C : ComponentData f) (d : V → ℕ) (T : ℕ) : Prop :=
  1 ≤ T ∧ ∀ v, 0 < d v → C.depth v + C.period ≤ T+1

/-- `HorizonOK` uses the largest depth of demanded labels, not of unused
    branches. Since period is positive it implies T >= demanded depth. -/
theorem demanded_depth_le (C : ComponentData f) (d : V → ℕ) (T : ℕ)
    (hT : HorizonOK C d T) {v : V} (hv : 0 < d v) : C.depth v ≤ T := by
  have hp := C.period_pos
  have h := hT.2 v hv
  omega

theorem horizon_mono (C : ComponentData f) (d : V → ℕ) {T U : ℕ}
    (h : HorizonOK C d T) (hle : T ≤ U) : HorizonOK C d U := by
  exact ⟨h.1.trans hle, fun v hv => (h.2 v hv).trans (Nat.add_le_add_right hle 1)⟩

noncomputable def cycleDemand (C : ComponentData f) (d : V → ℕ) : ℕ := by
  classical
  exact if ∃ v : V, C.depth v = 0 ∧ 0 < d v then 1 else 0

/-- Bottom-up recurrence, unrolled for finitely many levels. The value at a
    cycle vertex is irrelevant: no cycle vertex is a predecessor of a
    transient vertex. -/
def needAt (f : V → V) (d : V → ℕ) : ℕ → V → ℕ
  | 0, v => d v
  | k+1, v => max (d v) (∑ u : V, if f u = v then needAt f d k u else 0)

def need (C : ComponentData f) (d : V → ℕ) (v : V) : ℕ := needAt f d C.height v

def incoming (f : V → V) (m : V → ℕ) (v : V) : ℕ := ∑ u : V, if f u = v then m u else 0

def treeRootNeed (C : ComponentData f) (d : V → ℕ) : ℕ :=
  ∑ v : V, if C.depth v = 1 then need C d v else 0

noncomputable def requiredPrefixes (C : ComponentData f) (d : V → ℕ) : ℕ :=
  max (treeRootNeed C d) (cycleDemand C d)

theorem transient_predecessor (C : ComponentData f) {u v : V}
    (huv : f u = v) (hv : 0 < C.depth v) : C.depth u = C.depth v+1 := by
  have h := C.depth_step u
  rw [huv] at h
  omega

/-- Any inventory satisfying the transient recurrence has exactly the
    unrolled value at a transient label. Proof is induction on remaining tree height. -/
theorem recurrence_unique_aux (C : ComponentData f) (d m : V → ℕ)
    (hm : ∀ v, 0 < C.depth v → m v = max (d v) (incoming f m v)) (k : ℕ) :
    ∀ v, 0 < C.depth v → C.height-C.depth v ≤ k → m v = needAt f d k v := by
  induction k with
  | zero =>
    intro v hv hk
    have hz : incoming f m v = 0 := by
      unfold incoming
      apply Finset.sum_eq_zero
      intro u _
      have hu : f u ≠ v := by
        intro he
        have hh := transient_predecessor C he hv
        have hb := C.height_bound u
        omega
      simp [hu]
    rw [hm v hv, hz]
    simp [needAt]
  | succ k ih =>
    intro v hv hk
    rw [hm v hv]
    change max (d v) (incoming f m v) = max (d v) (∑ u : V, if f u = v then needAt f d k u else 0)
    apply congrArg (max (d v))
    unfold incoming
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = v
    · have hh := transient_predecessor C hu hv
      have he := ih u (by omega) (by omega)
      simp [hu, he]
    · simp [hu]

theorem recurrence_unique (C : ComponentData f) (d m : V → ℕ)
    (hm : ∀ v, 0 < C.depth v → m v = max (d v) (incoming f m v)) :
    ∀ v, 0 < C.depth v → m v = need C d v := by
  intro v hv
  exact recurrence_unique_aux C d m hm C.height v hv (Nat.sub_le _ _)

end IndexedRing
