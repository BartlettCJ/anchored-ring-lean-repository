import AnchoredRing.Words

/-! Complete each overlap table with integral residual margins, then pair the
incoming and outgoing copies of each maximal window at their common overlap. -/
namespace AnchoredRing

universe u
variable {Y : Type u} [Fintype Y]

private theorem hist_copies {I : Type*} [Fintype I] (b : I → ℕ) (i : I) :
    hist (fun p : Σ j, Fin (b j) => p.1) i = b i := by
  classical
  have inner (j : I) : (∑ _ : Fin (b j), if j = i then 1 else 0) =
      (if j = i then b j else 0) := by
    by_cases h : j = i <;> simp [h]
  simp only [hist, Fintype.sum_sigma, inner]
  simp

private theorem transport (r d : Y → ℕ) (h : ∑ x, r x = ∑ y, d y) :
    ∃ t : Y → Y → ℕ, (∀ x, ∑ y, t x y = r x) ∧ (∀ y, ∑ x, t x y = d y) := by
  classical
  let e : (Σ x, Fin (r x)) ≃ (Σ y, Fin (d y)) := Fintype.equivOfCardEq (by simpa)
  let t (x y : Y) := ∑ j : Fin (r x), if (e ⟨x,j⟩).1 = y then 1 else 0
  refine ⟨t, ?_, ?_⟩
  · intro x
    unfold t
    rw [Finset.sum_comm]
    simp
  · intro y
    change (∑ x, ∑ j : Fin (r x), _) = _
    rw [← Fintype.sum_sigma']
    exact (e.sum_comp (fun p => if p.1 = y then 1 else 0)).trans (hist_copies d y)

private theorem fill_table (b : Y → Y → ℕ) (R D : Y → ℕ)
    (hr : ∀ x, ∑ y, b x y ≤ R x) (hd : ∀ y, ∑ x, b x y ≤ D y)
    (h : ∑ x, R x = ∑ y, D y) :
    ∃ t : Y → Y → ℕ, (∀ x y, b x y ≤ t x y) ∧
      (∀ x, ∑ y, t x y = R x) ∧ (∀ y, ∑ x, t x y = D y) := by
  let r x := R x - ∑ y, b x y
  let d y := D y - ∑ x, b x y
  have row x : (∑ y, b x y) + r x = R x := Nat.add_sub_of_le (hr x)
  have col y : (∑ x, b x y) + d y = D y := Nat.add_sub_of_le (hd y)
  have equal : ∑ x, r x = ∑ y, d y := by
    simp_rw [← row, ← col] at h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (f := b)] at h
    omega
  obtain ⟨t, ht, ht'⟩ := transport r d equal
  exact ⟨fun x y => b x y + t x y, fun _ _ => Nat.le_add_right _ _,
    fun x => by simpa only [Finset.sum_add_distrib, ht] using row x,
    fun y => by simpa only [Finset.sum_add_distrib, ht'] using col y⟩

/-- Extend one balanced row, retaining both its margins. -/
private theorem lift_row {k} (b : Row Y (k+1)) (m : Row Y (k+2))
    (balance : ∀ u, left b u = right b u)
    (hl : ∀ w, left m w ≤ b w) (hr : ∀ w, right m w ≤ b w) :
    ∃ B : Row Y (k+2), (∀ w, m w ≤ B w) ∧
      (∀ w, left B w = b w) ∧ (∀ w, right B w = b w) := by
  classical
  have table (u : Word Y k) := fill_table
    (fun x y => m (Fin.cons x (Fin.snoc u y)))
    (fun x => b (Fin.cons x u)) (fun y => b (Fin.snoc u y))
    (fun x => by simpa only [Fin.cons_snoc_eq_snoc_cons] using hr (Fin.cons x u))
    (fun y => hl (Fin.snoc u y)) (balance u)
  choose t lower row col using table
  let B (w : Word Y (k+2)) := t (Fin.init (Fin.tail w)) (w 0) (w (Fin.last (k+1)))
  have cell (x : Y) (u : Word Y k) (y : Y) : B (Fin.cons x (Fin.snoc u y)) = t u x y := by
    change t _ _ _ = _
    simp only [Fin.tail_cons, Fin.init_snoc, Fin.cons_zero]
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro w
    induction w using Fin.consCases with | _ x v =>
      induction v using Fin.snocCases with | _ u y =>
        rw [cell]
        exact lower u x y
  · intro w
    induction w using Fin.snocCases with | _ u y =>
      simpa only [left, cell] using col u y
  · intro w
    induction w using Fin.consCases with | _ x u =>
      simpa only [right, ← Fin.cons_snoc_eq_snoc_cons, cell] using row u x

private theorem hist_card {P W : Type*} [Fintype P] (g : P → W) (w : W) :
    letI := Classical.decEq W
    Fintype.card {p // g p = w} = hist g w := by
  classical
  rw [Fintype.card_subtype, hist, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Two maps with identical histograms have a matching in each fibre. -/
private theorem pair_fibres {P W : Type*} [Fintype P] (g h : P → W)
    (he : ∀ w, hist g w = hist h w) :
    ∃ e : Equiv.Perm P, ∀ p, h (e p) = g p := by
  classical
  let matchAt (w : W) : {p // g p = w} ≃ {p // h p = w} :=
    Fintype.equivOfCardEq ((hist_card g w).trans ((he w).trans (hist_card h w).symm))
  refine ⟨(Equiv.sigmaFiberEquiv g).symm |>.trans
    ((Equiv.sigmaCongrRight matchAt).trans (Equiv.sigmaFiberEquiv h)), fun p => ?_⟩
  exact (matchAt (g p) ⟨p, rfl⟩).property

omit [Fintype Y] in
private theorem spell {P : Type*} {k} (e : Equiv.Perm P) (v : P → Word Y (k+1))
    (overlap : ∀ p, Fin.init (v (e p)) = Fin.tail (v p)) (p : P) (i : Fin (k+1)) :
    v (e^[i.val] p) 0 = v p i := by
  obtain ⟨j,hj⟩ := i
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hj' : j < k := by omega
    exact (ih (e p) (by omega)).trans (congrFun (overlap p) ⟨j,hj'⟩)

/-- Realise a balanced top row on its actual copies, including short cycles. -/
private theorem realize_row {k} (b : Row Y (k+1)) (hb : ∀ u, left b u = right b u) :
    ∃ A : Arrangement Y, ∀ w, A.count w = b w := by
  classical
  let P := Σ w : Word Y (k+1), Fin (b w)
  let v (p : P) := p.1
  have hv : hist v = b := funext (hist_copies b)
  obtain ⟨e, he⟩ := pair_fibres (fun p => Fin.tail (v p)) (fun p => Fin.init (v p))
    (fun w => by rw [← left_hist, ← right_hist, hv, hb])
  let A : Arrangement Y := ⟨P, e, fun p => v p 0⟩
  have hw : A.window (k+1) = v := funext fun p => funext fun i => spell e v he p i
  exact ⟨A, fun w => by rw [Arrangement.count, hw, hv]⟩

/-- Starting with exact counts at one level, satisfy all higher quotas within the fuel. -/
private theorem realize_from (a : Quota Y) (r k : ℕ) (b : Row Y (k+1))
    (hb : ∀ u, left b u = right b u) (hm : ∀ w, descend a (r+1) k w ≤ b w) :
    ∃ A : Arrangement Y, (∀ w, A.count w = b w) ∧
      ∀ j, k ≤ j → j ≤ k+r → ∀ w, a j w ≤ A.count w := by
  induction r generalizing k with
  | zero =>
    obtain ⟨A, hA⟩ := realize_row b hb
    refine ⟨A, hA, fun j hj hj' => ?_⟩
    have : j = k := by omega
    subst j
    exact fun w => (le_max_left _ _).trans ((hm w).trans_eq (hA w).symm)
  | succ r ih =>
    let m := descend a (r+1) (k+1)
    obtain ⟨B, hB, hL, hR⟩ := lift_row b m hb
      (fun w => (le_max_left _ _).trans ((le_max_right _ _).trans (hm w)))
      (fun w => (le_max_right _ _).trans ((le_max_right _ _).trans (hm w)))
    obtain ⟨A, hA, hquota⟩ := ih (k+1) B (fun w => (hL w).trans (hR w).symm) hB
    have exactRow (w) : A.count w = b w := by
      rw [← A.count_right w, ← hR w]
      exact congrArg (fun v => right v w) (funext hA)
    refine ⟨A, exactRow, fun j hj hj' w => ?_⟩
    by_cases h : j = k
    · subst j
      exact (le_max_left _ _).trans ((hm w).trans_eq (exactRow w).symm)
    · exact hquota j (by omega) (by omega) w

/-- Proposition 24.1: the entire letter inventory is attained in one host. -/
theorem hierarchical_attainment (a : Quota Y) (H : ℕ)
    (cut : ∀ k, H < k → ∀ w, a k w = 0) (pos : ∃ k w, 0 < a k w) :
    ∃ A : Host Y, Meets A.toArrangement a ∧ ∀ x, A.count (letter x) = bound a H 0 (letter x) := by
  let b := bound a H 0
  have hb (u : Word Y 0) : left b u = right b u := by
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg b
    rw [← word_one (Fin.cons x u), ← word_one (Fin.snoc u x)]
    simp [Fin.snoc_zero]
  obtain ⟨A, hA, hq⟩ := realize_from a H 0 b hb (fun _ => le_rfl)
  have meets : Meets A a := by
    intro k w
    by_cases hk : k ≤ H
    · exact hq k (Nat.zero_le _) (by omega) w
    · rw [cut k (by omega)]
      exact Nat.zero_le _
  obtain ⟨k, w, hpos⟩ := pos
  have hn : Nonempty A.Pos := by
    by_contra empty
    letI : IsEmpty A.Pos := ⟨fun p => empty ⟨p⟩⟩
    have := meets k w
    simp [Arrangement.count, hist] at this
    omega
  exact ⟨{ toArrangement := A, inhabitedPos := hn }, meets, fun x => hA (letter x)⟩

/-- The nonempty-host boundary case of Proposition 24.1. -/
theorem hierarchical_zero (a : Quota Y) (H : ℕ) (zero : ∀ k w, a k w = 0) :
    (∀ k w, bound a H k w = 0) ∧
    ∀ A : Host Y, ∃ x, bound a H 0 (letter x) < A.count (letter x) := by
  classical
  have hz k := bound_zero_above_support a H k (fun j _ => zero j)
  refine ⟨hz, fun A => ?_⟩
  obtain ⟨p⟩ := A.inhabitedPos
  let w := letter (A.label p)
  have occ : A.window 1 p = w := (word_one _).symm
  refine ⟨A.label p, ?_⟩
  rw [hz, Arrangement.count, hist]
  apply Nat.lt_of_succ_le
  apply le_trans _ (Finset.single_le_sum (fun q _ => Nat.zero_le _) (Finset.mem_univ p))
  simp [show A.window 1 p = letter (A.label p) from occ]

end AnchoredRing
