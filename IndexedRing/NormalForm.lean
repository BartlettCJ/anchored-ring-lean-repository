import IndexedRing.Component

/-! Single-component coordinatewise normal form. The key simplification is
    local count conservation: once all full segment ends are on the cycle,
    inventory at a transient v equals starts at v plus incoming inventory.
    No list of incoming subtrees or path-cover theorem is needed. -/
namespace IndexedRing
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {f : V → V}

def weightedInv (f : V → V) (T : ℕ) (F : Family V) (w : V → ℕ) : ℕ :=
  mass F (fun p => walkSum f w p.start (plen p+T))

theorem weightedInv_labels (T : ℕ) (F : Family V) (w : V → ℕ) :
    weightedInv f T F w = ∑ u : V, w u * inv f T F u := by
  induction F with
  | nil => simp [weightedInv, inv]
  | cons p F ih =>
    simp only [weightedInv, inv, mass_cons, Nat.mul_add, Finset.sum_add_distrib]
    have hh := walk_indicator_sum f w p.start (plen p+T)
    change walkSum f w p.start (plen p+T) + weightedInv f T F w =
      (∑ u : V, w u * inventory f T p u) + (∑ u : V, w u * inv f T F u)
    rw [ih]
    exact congrArg (fun x : ℕ => x + (∑ u : V, w u * inv f T F u)) hh

theorem full_ends_on_cycle (C : ComponentData f) (T : ℕ) (p : Prefix V)
    (h : C.depth p.start ≤ T) : C.depth (iter f p.start (plen p+T)) = 0 := by
  rw [depth_iter]
  omega

/-- Exact local balance. Counts are full segment inventories, not merely prefix
    counts. A transient label cannot be the next vertex beyond a full segment
    whose tail already reaches the cycle. -/
theorem transient_balance (C : ComponentData f) (T : ℕ) (F : Family V)
    (hdepth : ∀ p ∈ F, C.depth p.start ≤ T) (v : V) (hv : 0 < C.depth v) :
    inv f T F v = starts F v + incoming f (inv f T F) v := by
  have hp (p : Prefix V) (hm : p ∈ F) : inventory f T p v = hit v p.start +
      walkSum f (fun u => hit v (f u)) p.start (plen p+T) := by
    have hc := full_ends_on_cycle C T p (hdepth p hm)
    have hn : iter f p.start (plen p+T) ≠ v := by
      intro he; rw [he] at hc; omega
    have hb := walk_balance f (hit v) p.start (plen p+T)
    simpa [inventory, visits, hit, hn] using hb
  have hsum : inv f T F v = starts F v + weightedInv f T F (fun u => hit v (f u)) := by
    unfold inv starts weightedInv
    calc
      mass F (fun p => inventory f T p v) =
          mass F (fun p => hit v p.start + walkSum f (fun u => hit v (f u)) p.start (plen p+T)) :=
        mass_congr _ _ _ hp
      _ = _ := mass_add _ _ _
  rw [hsum, weightedInv_labels]
  apply congrArg (fun x => starts F v+x)
  unfold incoming
  apply Finset.sum_congr rfl
  intro u _
  by_cases he : f u = v <;> simp [hit, he]

theorem minimal_depth (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hm : meets f d F) (hmin : Minimal f T d F) :
    ∀ p ∈ F, C.depth p.start ≤ T := by
  intro p hp
  exact demanded_depth_le C d T hT (minimal_start_demand f T d F hm hmin p hp)

/-- A tail of a prefix starting at a transient v cannot return to v. -/
theorem own_transient_tail_zero (C : ComponentData f) (T : ℕ) (p : Prefix V)
    (hv : 0 < C.depth p.start) : tailHist f T p p.start = 0 := by
  by_contra hn
  have hpos : 0 < tailHist f T p p.start := by omega
  obtain ⟨i, _, hi⟩ := (visits_pos_iff f (f (lastLabel f p)) T p.start).mp hpos
  have he : iter f p.start (plen p+i) = p.start := by
    rw [iter_add]
    exact hi
  have h := depth_iter C p.start (plen p+i)
  rw [he] at h
  have hplen : 0 < plen p := by simp [plen]
  omega

/-- If some prefix starts at a transient v, no other tail in a minimum
    family can visit v. Such a visit would be a legal positive merge. -/
theorem minimal_no_tail_at_start (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hm : meets f d F) (hmin : Minimal f T d F) (q : Prefix V) (hq : q ∈ F)
    (hv : 0 < C.depth q.start) : tailMass f T F q.start = 0 := by
  obtain ⟨R, hR, _⟩ := extract_one hq
  have hqzero := own_transient_tail_zero C T q hv
  by_contra hn
  have hRpos : 0 < mass R (fun p => tailHist f T p q.start) := by
    have h := hR (fun p => tailHist f T p q.start)
    change mass F (fun p => tailHist f T p q.start) ≠ 0 at hn
    rw [hqzero] at h
    omega
  obtain ⟨p, hp, hpos⟩ := (mass_pos_iff R _).mp hRpos
  obtain ⟨S, hS, _⟩ := extract_one hp
  obtain ⟨i, hi, he⟩ := (visits_pos_iff f (f (lastLabel f p)) T q.start).mp hpos
  have he' : iter f (lastLabel f p) (i+1) = q.start := by
    rw [← iter_shift]; exact he
  have hbag : ∀ w : Prefix V → ℕ, mass F w = w p + w q + mass S w := by
    intro w; rw [hR w, hS w]; omega
  exact no_merge f T d F hm hmin p q S hbag (i+1) (by omega) (by omega) he'

/-- The transient recurrence follows from balance plus two actual exchanges. -/
theorem minimal_recurrence (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hm : meets f d F) (hmin : Minimal f T d F) :
    ∀ v, 0 < C.depth v → inv f T F v = max (d v) (incoming f (inv f T F) v) := by
  intro v hv
  have hb := transient_balance C T F (minimal_depth C T d F hT hm hmin) v hv
  have hmeet := hm v
  have hsplit := family_split f T F v
  by_cases hzero : starts F v = 0
  · have he : inv f T F v = incoming f (inv f T F) v := by omega
    have hle : d v ≤ incoming f (inv f T F) v := by omega
    rw [max_eq_right hle, he]
  · have hp : 0 < starts F v := by omega
    obtain ⟨q,hq,hqpos⟩ := (mass_pos_iff F (fun p : Prefix V => hit v p.start)).mp hp
    have hqv := hit_pos.mp hqpos
    have ht := (minimal_endpoints_tight f T d F hm hmin q hq).1
    have htail := minimal_no_tail_at_start C T d F hm hmin q hq (by rwa [hqv])
    rw [hqv] at ht htail
    have he : inv f T F v = d v := by omega
    have hle : incoming f (inv f T F) v ≤ d v := by omega
    rw [max_eq_left hle, he]

def transientBit (C : ComponentData f) (v : V) : ℕ := if 0 < C.depth v then 1 else 0

def rootBit (C : ComponentData f) (v : V) : ℕ := if C.depth v = 1 then 1 else 0

theorem cross_depth_one (C : ComponentData f) (v : V) :
    rootBit C v + transientBit C (f v) = transientBit C v := by
  have hs := C.depth_step v
  by_cases h0 : C.depth v = 0
  · simp [rootBit, transientBit, h0, hs]
  · by_cases h1 : C.depth v = 1
    · simp [rootBit, transientBit, h1, hs]
    · have hpos : 0 < C.depth v := by omega
      have hnext : 0 < C.depth (f v) := by omega
      simp [rootBit, transientBit, h1, hpos, hnext]

theorem walk_cross_depth_one (C : ComponentData f) (s : V) (k : ℕ) :
    walkSum f (rootBit C) s k + transientBit C (iter f s k) = transientBit C s := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [walk_succ, iter_succ]
    have h := cross_depth_one C (iter f s k)
    omega

theorem transient_start_count (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hm : meets f d F) (hmin : Minimal f T d F) :
    treeRootNeed C d = mass F (fun p => transientBit C p.start) := by
  have hrec := recurrence_unique C d (inv f T F) (minimal_recurrence C T d F hT hm hmin)
  have hsum : treeRootNeed C d = ∑ u : V, rootBit C u * inv f T F u := by
    unfold treeRootNeed
    apply Finset.sum_congr rfl
    intro u _
    by_cases he : C.depth u = 1
    · simp [rootBit, he, hrec u (by omega)]
    · simp [rootBit, he]
  rw [hsum, ← weightedInv_labels]
  unfold weightedInv
  apply mass_congr
  intro p hp
  have hd := minimal_depth C T d F hT hm hmin p hp
  have he := full_ends_on_cycle C T p hd
  simpa [transientBit, he] using walk_cross_depth_one C p.start (plen p+T)

/-- One cycle-origin prefix excludes every other occurrence in the component. -/
theorem cycle_start_singleton (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hm : meets f d F) (hmin : Minimal f T d F)
    (q : Prefix V) (hq : q ∈ F) (hc : C.depth q.start = 0) :
    F.length = 1 := by
  obtain ⟨R, hR, hmem⟩ := extract_one hq
  have hlen : F.length = 1+R.length := by
    have h := hR (fun _ => 1)
    simpa [mass_const] using h
  cases R with
  | nil => simpa using hlen
  | cons p S =>
    exfalso
    have hp : p ∈ F := hmem p (by simp)
    obtain ⟨j,hj,hbound,he⟩ := reach_cycle_positive C (lastLabel f p) q.start hc
    have hds := hT.2 p.start (minimal_start_demand f T d F hm hmin p hp)
    have hpdepth := depth_iter C p.start p.extra
    have hT' : j ≤ T+1 := by
      have hper : C.period ≤ T+1 := by omega
      have hend : C.depth (lastLabel f p) + C.period - 1 ≤ T+1 := by
        unfold lastLabel; omega
      exact hbound.trans (max_le hper hend)
    have hbag : ∀ w : Prefix V → ℕ, mass F w = w p + w q + mass S w := by
      intro w; rw [hR w, mass_cons]; omega
    exact no_merge f T d F hm hmin p q S hbag j hj hT' he

theorem minimal_prefix_count (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hm : meets f d F) (hmin : Minimal f T d F) :
    F.length = requiredPrefixes C d := by
  classical
  have hA := transient_start_count C T d F hT hm hmin
  by_cases hc : ∃ p ∈ F, C.depth p.start = 0
  · obtain ⟨q,hq,hqc⟩ := hc
    have hlen := cycle_start_singleton C T d F hT hm hmin q hq hqc
    obtain ⟨R,hR,_⟩ := extract_one hq
    have hRlen : R.length = 0 := by
      have hh := hR (fun _ => 1)
      simp only [mass_const, hlen, Nat.mul_one] at hh
      omega
    have hRnil : R = [] := by
      cases R with
      | nil => rfl
      | cons p R => simp at hRlen
    have hAz : treeRootNeed C d = 0 := by
      rw [hA, hR (fun p => transientBit C p.start), hRnil]
      simp [transientBit,hqc]
    have hcd : cycleDemand C d = 1 := by
      have he : ∃ v : V, C.depth v = 0 ∧ 0 < d v :=
        ⟨q.start, hqc, minimal_start_demand f T d F hm hmin q hq⟩
      simp [cycleDemand,he]
    simp [requiredPrefixes,hAz,hcd,hlen]
  · have hall : ∀ p ∈ F, transientBit C p.start = 1 := by
      intro p hp
      have hn : C.depth p.start ≠ 0 := fun hz => hc ⟨p,hp,hz⟩
      have hpos : 0 < C.depth p.start := by omega
      simp [transientBit,hpos]
    have hlen : treeRootNeed C d = F.length := by
      rw [hA, mass_congr F _ (fun _ => 1) hall, mass_const]
      simp
    have hcd : cycleDemand C d ≤ F.length := by
      by_cases hd : ∃ v : V, C.depth v = 0 ∧ 0 < d v
      · obtain ⟨v,_,hv⟩ := id hd
        have hpos : 0 < pre f F v := hv.trans_le (hm v)
        cases F with
        | nil => simp [pre] at hpos
        | cons p R => simp [cycleDemand,hd]
      · simp [cycleDemand,hd]
    unfold requiredPrefixes
    rw [hlen, max_eq_left hcd]

/-- Formal target for the normal form in Proposition 5.5.
    The binary-demand certificate bound is deliberately not in this structure. -/
structure Normal (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V) : Prop where
  feasible : meets f d F
  count_eq : F.length = requiredPrefixes C d
  transient_eq : ∀ v, 0 < C.depth v → inv f T F v = need C d v
  start_demand : ∀ p ∈ F, 0 < d p.start
  end_demand : ∀ p ∈ F, 0 < d (lastLabel f p)
  no_cycle_prefix : cycleDemand C d = 0 → ∀ p ∈ F, ∀ i, i < plen p →
    0 < C.depth (iter f p.start i)

theorem coordinatewise_normal_form (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hF : meets f d F) :
    ∃ G : Family V, dom f T G F ∧ G.length ≤ F.length ∧ Normal C T d G := by
  obtain ⟨G,hG,hdom,hlen,hmin⟩ := exists_minimal f T d F hF
  refine ⟨G,hdom,hlen,⟨hG, minimal_prefix_count C T d G hT hG hmin,
    recurrence_unique C d (inv f T G) (minimal_recurrence C T d G hT hG hmin),
    minimal_start_demand f T d G hG hmin, minimal_end_demand f T d G hG hmin, ?_⟩⟩
  intro hzero p hp i hi
  have hd := minimal_end_demand f T d G hG hmin p hp
  have hn : C.depth (lastLabel f p) ≠ 0 := by
    intro hc
    have he : ∃ v : V, C.depth v = 0 ∧ 0 < d v := ⟨lastLabel f p,hc,hd⟩
    simp [cycleDemand,he] at hzero
  have he := depth_iter C p.start p.extra
  have hi' := depth_iter C p.start i
  change C.depth (iter f p.start p.extra) ≠ 0 at hn
  have hil : i ≤ p.extra := by simp [plen] at hi; omega
  omega

/-- The fixed-point/tree inventory vector really is a coordinatewise lower bound
    for every feasible segment family at the declared horizon. -/
theorem transient_lower_bound (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hF : meets f d F) (v : V) (hv : 0 < C.depth v) :
    need C d v ≤ inv f T F v := by
  obtain ⟨G,hdom,_,hn⟩ := coordinatewise_normal_form C T d F hT hF
  rw [← hn.transient_eq v hv]
  exact hdom v

/-- The exact prefix total is a lower bound for every feasible family.
    The minimizer was chosen within the original family's prefix-count bound. -/
theorem prefix_count_lower_bound (C : ComponentData f) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hT : HorizonOK C d T) (hF : meets f d F) : requiredPrefixes C d ≤ F.length := by
  obtain ⟨G,_,hlen,hn⟩ := coordinatewise_normal_form C T d F hT hF
  rw [← hn.count_eq]
  exact hlen

end IndexedRing
