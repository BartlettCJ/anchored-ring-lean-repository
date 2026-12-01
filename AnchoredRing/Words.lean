import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate

/-! Words have an explicit length. Row zero of a quota counts single letters. -/
namespace AnchoredRing

universe u
variable {Y : Type u}

abbrev Word (Y : Type u) (n : ℕ) := Fin n → Y
abbrev Row (Y : Type u) (n : ℕ) := Word Y n → ℕ
abbrev Quota (Y : Type u) := (k : ℕ) → Row Y (k + 1)

def letter (x : Y) : Word Y 1 := fun _ => x

theorem word_one (w : Word Y 1) : letter (w 0) = w :=
  funext fun i => congrArg w (Subsingleton.elim 0 i)

variable [Fintype Y]

def left {n} (b : Row Y (n+1)) (w : Word Y n) := ∑ x, b (Fin.cons x w)
def right {n} (b : Row Y (n+1)) (w : Word Y n) := ∑ y, b (Fin.snoc w y)

def descend (a : Quota Y) : (r k : ℕ) → Row Y (k+1)
  | 0, _ => fun _ => 0
  | r+1, k => fun w => max (a k w)
      (max (left (descend a r (k+1)) w) (right (descend a r (k+1)) w))

/-- H bounds the horizon (word length minus one) of every positive quota. -/
def bound (a : Quota Y) (H k : ℕ) := descend a (H+1-k) k

theorem bound_step (a : Quota Y) {H k : ℕ} (hk : k ≤ H) (w : Word Y (k+1)) :
    bound a H k w = max (a k w)
      (max (left (bound a H (k+1)) w) (right (bound a H (k+1)) w)) := by
  unfold bound
  rw [show H+1-k = (H+1-(k+1))+1 by omega]
  rfl

/-- A cutoff may exceed the last positive row. The intervening rows vanish. -/
theorem bound_zero_above_support (a : Quota Y) (H k : ℕ)
    (hz : ∀ j, k ≤ j → ∀ w, a j w = 0) (w : Word Y (k+1)) : bound a H k w = 0 := by
  have aux (r j : ℕ) (hj : k ≤ j) (v : Word Y (j+1)) : descend a r j v = 0 := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      simp [descend, hz j hj, left, right, ih (j+1) (Nat.le_succ_of_le hj)]
  exact aux _ k le_rfl w

/-- A finite labelled permutation. The intermediate construction can have zero positions. -/
structure Arrangement (Y : Type u) where
  Pos : Type u
  [finitePos : Fintype Pos]
  next : Equiv.Perm Pos
  label : Pos → Y

attribute [instance] Arrangement.finitePos

structure Host (Y : Type u) extends Arrangement Y where
  [inhabitedPos : Nonempty Pos]

attribute [instance] Host.inhabitedPos

noncomputable def hist {P W : Type*} [Fintype P] (g : P → W) (w : W) : ℕ := by
  classical exact ∑ p, if g p = w then 1 else 0

def Arrangement.window (A : Arrangement Y) (n : ℕ) (p : A.Pos) : Word Y n :=
  fun i => A.label (A.next^[i.val] p)

noncomputable def Arrangement.count (A : Arrangement Y) {n} (w : Word Y n) :=
  hist (A.window n) w

theorem hist_perm {P W : Type*} [Fintype P] (e : Equiv.Perm P) (g : P → W) (w : W) :
    hist (fun p => g (e p)) w = hist g w := by
  classical exact Equiv.sum_comp e (fun p => if g p = w then 1 else 0)

theorem left_hist {P : Type*} [Fintype P] {n} (g : P → Word Y (n+1)) (w : Word Y n) :
    left (hist g) w = hist (fun p => Fin.tail (g p)) w := by
  classical
  unfold left hist
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs => arg 2; intro x; rw [← Fin.cons_self_tail (g p), Fin.cons_inj]
  by_cases h : Fin.tail (g p) = w <;> simp [h]

theorem right_hist {P : Type*} [Fintype P] {n} (g : P → Word Y (n+1)) (w : Word Y n) :
    right (hist g) w = hist (fun p => Fin.init (g p)) w := by
  classical
  unfold right hist
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs => arg 2; intro x; rw [← Fin.snoc_init_self (g p), Fin.snoc_inj]
  by_cases h : Fin.init (g p) = w <;> simp [h]

theorem Arrangement.count_left (A : Arrangement Y) {n} (w : Word Y n) :
    left (A.count (n := n+1)) w = A.count w := by
  change left (hist (A.window (n+1))) w = hist (A.window n) w
  rw [left_hist]
  have eqn (p : A.Pos) : Fin.tail (A.window (n+1) p) = A.window n (A.next p) := by
    funext i
    exact congrArg A.label (Function.iterate_succ_apply _ _ _)
  simp_rw [eqn]
  exact hist_perm A.next _ _

theorem Arrangement.count_right (A : Arrangement Y) {n} (w : Word Y n) :
    right (A.count (n := n+1)) w = A.count w :=
  right_hist (A.window _) w

def Meets (A : Arrangement Y) (a : Quota Y) := ∀ k w, a k w ≤ A.count w

theorem descend_le_count (A : Arrangement Y) (a : Quota Y) (h : Meets A a) (r k) (w : Word Y (k+1)) :
    descend a r k w ≤ A.count w := by
  induction r generalizing k with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    apply max_le (h k w)
    apply max_le
    · rw [← A.count_left w]
      exact Finset.sum_le_sum (fun x _ => ih _ (Fin.cons x w))
    · rw [← A.count_right w]
      exact Finset.sum_le_sum (fun y _ => ih _ (Fin.snoc w y))

theorem hierarchical_lower (A : Host Y) (a : Quota Y) (H : ℕ) (h : Meets A.toArrangement a)
    (k : ℕ) (w : Word Y (k+1)) : bound a H k w ≤ A.count w :=
  descend_le_count _ _ h _ _ _

end AnchoredRing
