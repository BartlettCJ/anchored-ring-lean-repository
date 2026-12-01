import AnchoredRing.Attainment
import Mathlib.Data.Finset.Lattice.Fold

/-! The two word-extension sums on orbit words are the predecessor sum and
one continuation. The latter is absorbed by nesting in the plain countdown. -/
namespace AnchoredRing

universe u
variable {Y : Type u}

def orbit (f : Y → Y) (k : ℕ) (x : Y) : Word Y (k+1) :=
  fun i => f^[i.val] x

@[simp] theorem orbit_head (f : Y → Y) (k : ℕ) (x : Y) : orbit f k x 0 = x := rfl

private theorem orbit_cons (f : Y → Y) (k : ℕ) (x : Y) :
    Fin.cons x (orbit f k (f x)) = orbit f (k+1) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [orbit, Function.iterate_succ_apply]

private theorem orbit_snoc (f : Y → Y) (k : ℕ) (x : Y) :
    Fin.snoc (orbit f k x) (f^[k+1] x) = orbit f (k+1) x := by
  rw [← Fin.snoc_init_self (orbit f (k+1) x)]
  rfl

variable [Fintype Y] [DecidableEq Y]

def orbitRow (f : Y → Y) (k : ℕ) (z : Y → ℕ) (w : Word Y (k+1)) :=
  if w = orbit f k (w 0) then z (w 0) else 0

/-- The push-forward definition of the 30 November anchored countdown. -/
def push (f : Y → Y) (z : Y → ℕ) (y : Y) :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = y), z x

private theorem push_mono (f : Y → Y) {v z : Y → ℕ} (h : ∀ x, v x ≤ z x) (x : Y) :
    push f v x ≤ push f z x :=
  Finset.sum_le_sum (fun y _ => h y)

private theorem left_orbit (f : Y → Y) (k : ℕ) (z : Y → ℕ) (w : Word Y (k+1)) :
    left (orbitRow f (k+1) z) w = orbitRow f k (push f z) w := by
  classical
  have equiv (x : Y) : w = orbit f k (f x) ↔ w = orbit f k (w 0) ∧ f x = w 0 := by
    constructor
    · intro h
      have e : w 0 = f x := congrFun h 0
      exact ⟨by rwa [e], e.symm⟩
    · rintro ⟨h,e⟩
      rwa [e]
  simp only [left, orbitRow, Fin.cons_zero, ← orbit_cons f k, Fin.cons_inj,
    true_and, equiv]
  by_cases h : w = orbit f k (w 0)
  · simp only [eq_true h, true_and, if_true, push, Finset.sum_filter]
  · simp only [eq_false h, false_and, ite_false, Finset.sum_const_zero]

private theorem right_orbit (f : Y → Y) (k : ℕ) (z : Y → ℕ) (w : Word Y (k+1)) :
    right (orbitRow f (k+1) z) w = orbitRow f k z w := by
  classical
  have head (y : Y) : (Fin.snoc w y : Word Y (k+2)) 0 = w 0 := by
    change (Fin.snoc w y : Word Y (k+2)) (0 : Fin (k+1)).castSucc = _
    rw [Fin.snoc_castSucc]
  simp only [right, orbitRow, head, ← orbit_snoc f k, Fin.snoc_inj]
  by_cases h : w = orbit f k (w 0)
  · simp only [eq_true h, true_and, if_true, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [eq_false h, false_and, ite_false, Finset.sum_const_zero]

/-- q records the greatest requested multiplicity at each exact horizon. -/
def orbitQuota (f : Y → Y) (q : ℕ → Y → ℕ) : Quota Y :=
  fun k => orbitRow f k (q k)

/-- Maximum demand among the next r horizons starting at k. -/
def demand (q : ℕ → Y → ℕ) : ℕ → ℕ → Y → ℕ
  | 0, _, _ => 0
  | r+1, k, x => max (q k x) (demand q r (k+1) x)

/-- E(k) with r rows left before the zero boundary. -/
def plain (f : Y → Y) (q : ℕ → Y → ℕ) : ℕ → ℕ → Y → ℕ
  | 0, _, _ => 0
  | r+1, k, x => max (demand q (r+1) k x) (push f (plain f q r (k+1)) x)

private theorem demand_le_plain (f : Y → Y) (q : ℕ → Y → ℕ) (r k) (x : Y) :
    demand q r k x ≤ plain f q r k x := by
  cases r with
  | zero => rfl
  | succ => exact le_max_left _ _

/-- Lemma 2.1(a), in horizon coordinates. -/
theorem plain_nested (f : Y → Y) (q : ℕ → Y → ℕ) (r k) (x : Y) :
    plain f q r (k+1) x ≤ plain f q (r+1) k x := by
  induction r generalizing k x with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    apply max_le
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (push_mono f (ih (k+1)) x).trans (le_max_right _ _)

/-- Includes zero bounds on every non-orbit word. -/
theorem orbit_descend (f : Y → Y) (q : ℕ → Y → ℕ) (r k : ℕ) :
    descend (orbitQuota f q) r k = orbitRow f k (plain f q r k) := by
  induction r generalizing k with
  | zero =>
    funext w
    simp [descend, orbitRow, plain]
  | succ r ih =>
    funext w
    simp only [descend, ih, left_orbit, right_orbit, orbitQuota, orbitRow]
    by_cases h : w = orbit f k (w 0)
    · simp only [eq_true h, if_true]
      have h₁ := plain_nested f q r k (w 0)
      have h₂ := demand_le_plain f q r (k+1) (w 0)
      simp only [plain, demand] at h₁ ⊢
      omega
    · simp only [eq_false h, ite_false, max_self]

def Arrangement.Good (A : Arrangement Y) (f : Y → Y) (k : ℕ) (p : A.Pos) :=
  ∀ j, j < k → A.label (A.next^[j+1] p) = f (A.label (A.next^[j] p))

omit [Fintype Y] [DecidableEq Y] in
theorem good_iff_occurs (A : Arrangement Y) (f : Y → Y) (k : ℕ) (p : A.Pos) (x : Y) :
    A.label p = x ∧ A.Good f k p ↔ A.window (k+1) p = orbit f k x := by
  constructor
  · rintro ⟨hx,h⟩
    funext i
    obtain ⟨j,hj⟩ := i
    change A.label (A.next^[j] p) = f^[j] x
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [h j (by omega), Function.iterate_succ_apply' f]
      exact congrArg f (ih (by omega))
  · intro h
    refine ⟨congrFun h 0, fun j hj => ?_⟩
    have h₁ := congrFun h (⟨j+1, by omega⟩ : Fin (k+1))
    have h₀ := congrFun h (⟨j, by omega⟩ : Fin (k+1))
    exact h₁.trans ((Function.iterate_succ_apply' f j x).trans (congrArg f h₀.symm))

def MeetsMap (A : Arrangement Y) (f : Y → Y) (q : ℕ → Y → ℕ) :=
  ∀ k x, q k x ≤ A.count (orbit f k x)

omit [Fintype Y] in
theorem meets_orbitQuota (A : Arrangement Y) (f : Y → Y) (q : ℕ → Y → ℕ) :
    Meets A (orbitQuota f q) ↔ MeetsMap A f q := by
  constructor
  · intro h k x
    simpa [orbitQuota, orbitRow] using h k (orbit f k x)
  · intro h k w
    by_cases hw : w = orbit f k (w 0)
    · simpa only [orbitQuota, orbitRow, eq_true hw, if_true] using (h k (w 0)).trans_eq
        (congrArg A.count hw.symm)
    · simp [orbitQuota, orbitRow, hw]

private theorem bound_letter (f : Y → Y) (q : ℕ → Y → ℕ) (H : ℕ) (x : Y) :
    bound (orbitQuota f q) H 0 (letter x) = plain f q (H+1) 0 x := by
  have h : letter x = orbit f 0 x := word_one (orbit f 0 x)
  rw [bound, Nat.sub_zero, orbit_descend, orbitRow]
  change (if letter x = orbit f 0 x then _ else 0) = _
  rw [if_pos h]
  rfl

/-- The least-supply assertion of Theorem 1.4, including its universal lower bound. -/
theorem least_supply (f : Y → Y) (q : ℕ → Y → ℕ) (H : ℕ)
    (cut : ∀ k, H < k → ∀ x, q k x = 0) (pos : ∃ k x, 0 < q k x) :
    (∃ A : Host Y, MeetsMap A.toArrangement f q ∧
      ∀ x, A.count (letter x) = plain f q (H+1) 0 x) ∧
    (∀ A : Host Y, MeetsMap A.toArrangement f q →
      ∀ x, plain f q (H+1) 0 x ≤ A.count (letter x)) := by
  obtain ⟨k,x,hx⟩ := pos
  obtain ⟨A, meets, inv⟩ := hierarchical_attainment (orbitQuota f q) H
    (fun j hj w => by simp [orbitQuota, orbitRow, cut j hj]) ⟨k, orbit f k x, by
      simpa [orbitQuota, orbitRow] using hx⟩
  exact ⟨⟨A, (meets_orbitQuota _ _ _).mp meets, fun y => (inv y).trans (bound_letter ..)⟩,
    fun B h y => (bound_letter f q H y).symm.le.trans
      (hierarchical_lower B _ H ((meets_orbitQuota _ _ _).mpr h) 0 (letter y))⟩

/-- A requirement triple of the paper. -/
structure Requirement (Y : Type u) where
  label : Y
  horizon : ℕ
  count : ℕ
  positive : 0 < count

def exactQuota (D : Finset (Requirement Y)) (k : ℕ) (x : Y) :=
  D.sup fun d => if d.horizon = k ∧ d.label = x then d.count else 0

def MeetsRequirements (A : Arrangement Y) (f : Y → Y) (D : Finset (Requirement Y)) :=
  ∀ d ∈ D, d.count ≤ A.count (orbit f d.horizon d.label)

omit [Fintype Y] in
private theorem quota_ge {D : Finset (Requirement Y)} {d : Requirement Y} (hd : d ∈ D) :
    d.count ≤ exactQuota D d.horizon d.label := by
  simpa [exactQuota] using Finset.le_sup
    (f := fun r : Requirement Y => if r.horizon = d.horizon ∧ r.label = d.label then r.count else 0) hd

omit [Fintype Y] in
private theorem requirements_iff (A : Arrangement Y) (f : Y → Y) (D : Finset (Requirement Y)) :
    MeetsRequirements A f D ↔ MeetsMap A f (exactQuota D) := by
  constructor
  · intro h k x
    apply Finset.sup_le
    intro d hd
    split_ifs with he
    · obtain ⟨rfl,rfl⟩ := he
      exact h d hd
    · exact Nat.zero_le _
  · intro h d hd
    exact (quota_ge hd).trans (h _ _)

/-- The paper's finite-set formulation, with its own cutoff H and mixed horizons. -/
theorem least_supply_requirements (f : Y → Y) (D : Finset (Requirement Y)) (hD : D.Nonempty) :
    let E := plain f (exactQuota D) (D.sup Requirement.horizon + 1) 0
    (∃ A : Host Y, MeetsRequirements A.toArrangement f D ∧ ∀ x, A.count (letter x) = E x) ∧
    ∀ A : Host Y, MeetsRequirements A.toArrangement f D → ∀ x, E x ≤ A.count (letter x) := by
  obtain ⟨d,hd⟩ := hD
  have cut (k) (hk : D.sup Requirement.horizon < k) (x) : exactQuota D k x = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro r hr
    have hlt := (Finset.le_sup (f := Requirement.horizon) hr).trans_lt hk
    simp [hlt.ne]
  obtain ⟨⟨A,hA,inv⟩,lower⟩ := least_supply f (exactQuota D) _ cut
    ⟨d.horizon,d.label,d.positive.trans_le (quota_ge hd)⟩
  exact ⟨⟨A,(requirements_iff _ _ _).mpr hA,inv⟩,
    fun B hB => lower B ((requirements_iff _ _ _).mp hB)⟩

end AnchoredRing
