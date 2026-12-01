import IndexedRing.NormalForm

/-! Exact periodic translation of the entire upward-closed segment inventory
    region, not merely of one weighted objective. The all-legal branch is
    intentionally separate. -/
namespace IndexedRing
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {f : V → V}

theorem segment_extend (C : ComponentData f) (T : ℕ) (p : Prefix V)
    (hd : C.depth p.start ≤ T) (k : ℕ) (v : V) :
    inventory f (T+k*C.period) p v = inventory f T p v + k*cycleBit C v := by
  have hc := full_ends_on_cycle C T p hd
  have hl : plen p+(T+k*C.period) = (plen p+T)+k*C.period := by omega
  unfold inventory visits
  rw [hl, walk_add f (hit v) p.start (plen p+T) (k*C.period)]
  change visits f p.start (plen p+T) v +
    visits f (iter f p.start (plen p+T)) (k*C.period) v = _
  rw [cycle_visits_mul C _ v hc k]
  rfl

theorem family_extend (C : ComponentData f) (T : ℕ) (F : Family V)
    (hd : ∀ p ∈ F, C.depth p.start ≤ T) (k : ℕ) (v : V) :
    inv f (T+k*C.period) F v = inv f T F v + F.length*k*cycleBit C v := by
  unfold inv
  calc
    mass F (fun p => inventory f (T+k*C.period) p v) =
        mass F (fun p => inventory f T p v+k*cycleBit C v) :=
      mass_congr _ _ _ (fun p hp => segment_extend C T p (hd p hp) k v)
    _ = _ := by rw [mass_add, mass_const, Nat.mul_assoc]

noncomputable def increment (C : ComponentData f) (d : V → ℕ) (k : ℕ) (v : V) : ℕ :=
  requiredPrefixes C d * k * cycleBit C v

def SegmentFeasible (f : V → V) (T : ℕ) (d m : V → ℕ) : Prop :=
  ∃ F : Family V, meets f d F ∧ ∀ v, inv f T F v ≤ m v

/-- Exact translation for one connected functional component.
    `HorizonOK` is the reachable-only bound: T >= max(1, max_d(depth+period-1)).
    The representation theorem for a general functional map as such components
    is a separate bridge obligation, explicitly not assumed to be kernel-checked. -/
theorem inventory_translation (C : ComponentData f) (T : ℕ) (d m : V → ℕ)
    (hT : HorizonOK C d T) (k : ℕ) :
    SegmentFeasible f (T+k*C.period) d m ↔
      ∃ m0 : V → ℕ, SegmentFeasible f T d m0 ∧
        ∀ v, m v = m0 v + increment C d k v := by
  constructor
  · rintro ⟨F,hF,hcap⟩
    have hlong : HorizonOK C d (T+k*C.period) := horizon_mono C d hT (by omega)
    obtain ⟨G,hdom,_,hn⟩ := coordinatewise_normal_form C (T+k*C.period) d F hlong hF
    have hdepth : ∀ p ∈ G, C.depth p.start ≤ T := fun p hp =>
      demanded_depth_le C d T hT (hn.start_demand p hp)
    have hshift (v : V) : inv f (T+k*C.period) G v = inv f T G v + increment C d k v := by
      simpa only [increment, hn.count_eq] using family_extend C T G hdepth k v
    let m0 : V → ℕ := fun v => m v - increment C d k v
    refine ⟨m0,⟨G,hn.feasible,?_⟩,?_⟩
    · intro v
      have ha := hcap v
      have hb := hdom v
      have hc := hshift v
      dsimp [m0]
      omega
    · intro v
      have ha := hcap v
      have hb := hdom v
      have hc := hshift v
      dsimp [m0]
      omega
  · rintro ⟨m0,⟨F,hF,hcap⟩,hm⟩
    obtain ⟨G,hdom,_,hn⟩ := coordinatewise_normal_form C T d F hT hF
    have hdepth : ∀ p ∈ G, C.depth p.start ≤ T := fun p hp =>
      demanded_depth_le C d T hT (hn.start_demand p hp)
    refine ⟨G,hn.feasible,?_⟩
    intro v
    rw [family_extend C T G hdepth k v, hn.count_eq, hm v]
    have hle := (hdom v).trans (hcap v)
    change inv f T G v + increment C d k v ≤ m0 v+increment C d k v
    exact Nat.add_le_add_right hle _

/-- A more algorithmically useful form: translate caps down, first checking
    for negative residual capacities. Natural subtraction alone is not enough. -/
theorem translation_residual (C : ComponentData f) (T : ℕ) (d m : V → ℕ)
    (hT : HorizonOK C d T) (k : ℕ) :
    SegmentFeasible f (T+k*C.period) d m ↔
      (∀ v, increment C d k v ≤ m v) ∧
      SegmentFeasible f T d (fun v => m v - increment C d k v) := by
  rw [inventory_translation C T d m hT k]
  constructor
  · rintro ⟨m0,hfeas,hm⟩
    have he : (fun v => m v - increment C d k v) = m0 := by
      funext v; rw [hm v]; omega
    refine ⟨?_,?_⟩
    · intro v; rw [hm v]; omega
    · rw [he]; exact hfeas
  · rintro ⟨hcap,hfeas⟩
    refine ⟨fun v => m v - increment C d k v,hfeas,?_⟩
    intro v; have h := hcap v; dsimp only; omega

/-- The exceptional all-legal inventories are NOT translated. `E` must be
    the horizon-independent eligible-cycle predicate from the earlier paper.
    This theorem supplies the set-theoretic step, not a new proof of that
    paper's circular-word/segment-certificate equivalence. -/
theorem translation_with_exception (C : ComponentData f) (T : ℕ) (d m : V → ℕ)
    (hT : HorizonOK C d T) (k : ℕ) (E : (V → ℕ) → Prop) :
    (SegmentFeasible f (T+k*C.period) d m ∨ E m) ↔
      ((∃ m0 : V → ℕ, SegmentFeasible f T d m0 ∧
        ∀ v, m v = m0 v + increment C d k v) ∨ E m) := by
  rw [inventory_translation C T d m hT k]

/-- Independent components can be assembled without enumerating a common
    least-common-multiple period. This is a dependent product of inventory
    regions with exact componentwise shifts. -/
theorem product_translation {I : Type*} {A : I → Type*}
    (P Q : (i : I) → (A i → ℕ) → Prop)
    (delta m : (i : I) → A i → ℕ)
    (h : ∀ i b, Q i b ↔ ∃ a : A i → ℕ, P i a ∧ ∀ v, b v = a v + delta i v) :
    (∀ i, Q i (m i)) ↔ ∃ a : (i : I) → A i → ℕ,
      (∀ i, P i (a i)) ∧ ∀ i v, m i v = a i v + delta i v := by
  constructor
  · intro hm
    let a : (i : I) → A i → ℕ := fun i v => m i v - delta i v
    have hcap : ∀ i v, delta i v ≤ m i v := by
      intro i v
      obtain ⟨b,_,hb⟩ := (h i (m i)).mp (hm i)
      rw [hb v]; omega
    refine ⟨a,?_,?_⟩
    · intro i
      obtain ⟨b,hb,he⟩ := (h i (m i)).mp (hm i)
      have hEq : a i = b := by
        funext v; dsimp [a]; rw [he v]; omega
      rw [hEq]; exact hb
    · intro i v; dsimp [a]; have hle := hcap i v; omega
  · rintro ⟨a,ha,he⟩ i
    exact (h i (m i)).mpr ⟨a i,ha i,he i⟩

def weightedCost (w : V → ℚ) (m : V → ℕ) : ℚ := ∑ v : V, w v * (m v : ℚ)

theorem cost_add (w : V → ℚ) (a b : V → ℕ) :
    weightedCost w (fun v => a v+b v) = weightedCost w a+weightedCost w b := by
  simp [weightedCost, Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- Equality of the minimum rational linear objective under exact translation.
    A minimum witness at the shorter horizon is supplied, not an infimum
    existence theorem or a polynomial-time complexity assertion. -/
theorem minimum_translates (C : ComponentData f) (T : ℕ) (d m0 : V → ℕ)
    (hT : HorizonOK C d T) (k : ℕ) (w : V → ℚ)
    (hm0 : SegmentFeasible f T d m0)
    (hmin : ∀ m, SegmentFeasible f T d m → weightedCost w m0 ≤ weightedCost w m) :
    SegmentFeasible f (T+k*C.period) d (fun v => m0 v+increment C d k v) ∧
    ∀ m, SegmentFeasible f (T+k*C.period) d m →
      weightedCost w (fun v => m0 v+increment C d k v) ≤ weightedCost w m := by
  constructor
  · exact (inventory_translation C T d _ hT k).mpr ⟨m0,hm0,fun _ => rfl⟩
  · intro m hm
    obtain ⟨m1,hf,he⟩ := (inventory_translation C T d m hT k).mp hm
    have hEq : m = (fun v => m1 v+increment C d k v) := funext he
    rw [hEq, cost_add w m0 _, cost_add w m1 _]
    exact add_le_add_right (hmin m1 hf) _

end IndexedRing
