import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-! Natural-valued finite walk sums. The prefix length is in labels, not edges.
    Lean 4.19.0 and mathlib v4.19.0. -/
namespace IndexedRing

open scoped BigOperators
variable {V : Type*}

def iter (f : V → V) (s : V) : ℕ → V
  | 0 => s
  | k+1 => f (iter f s k)

@[simp] theorem iter_zero (f : V → V) (s : V) : iter f s 0 = s := rfl
@[simp] theorem iter_succ (f : V → V) (s : V) (k : ℕ) :
    iter f s (k+1) = f (iter f s k) := rfl

@[simp] theorem iter_one (f : V → V) (s : V) : iter f s 1 = f s := rfl

theorem iter_add (f : V → V) (s : V) (i j : ℕ) :
    iter f s (i+j) = iter f (iter f s i) j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.add_succ, iter_succ, ih]

theorem iter_shift (f : V → V) (s : V) (k : ℕ) :
    iter f (f s) k = iter f s (k+1) := by
  simpa [Nat.add_comm] using (iter_add f s 1 k).symm

def walkSum (f : V → V) (w : V → ℕ) (s : V) : ℕ → ℕ
  | 0 => 0
  | k+1 => walkSum f w s k + w (iter f s k)

@[simp] theorem walk_zero (f : V → V) (w : V → ℕ) (s : V) :
    walkSum f w s 0 = 0 := rfl
@[simp] theorem walk_succ (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f w s (k+1) = walkSum f w s k + w (iter f s k) := rfl
@[simp] theorem walk_one (f : V → V) (w : V → ℕ) (s : V) :
    walkSum f w s 1 = w s := by simp [walkSum, iter]

theorem walk_add (f : V → V) (w : V → ℕ) (s : V) (i j : ℕ) :
    walkSum f w s (i+j) =
      walkSum f w s i + walkSum f w (iter f s i) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.add_succ, walk_succ, iter_add, ih, Nat.add_assoc]

theorem walk_mono_length (f : V → V) (w : V → ℕ) (s : V)
    {a b : ℕ} (hab : a ≤ b) : walkSum f w s a ≤ walkSum f w s b := by
  have h : b = a + (b-a) := by omega
  rw [h, walk_add]
  omega

theorem walk_head (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f w s (k+1) = w s + walkSum f w (f s) k := by
  simpa [Nat.add_comm] using walk_add f w s 1 k

theorem walk_shift (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f (fun v => w (f v)) s k = walkSum f w (f s) k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [walk_succ, ih, iter_shift, iter_succ]

/-- A conservation identity: every visit except the first has an incoming edge. -/
theorem walk_balance (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f w s k + w (iter f s k) =
      w s + walkSum f (fun u => w (f u)) s k := by
  rw [walk_shift, ← walk_head, walk_succ]

theorem walk_range (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f w s k = ∑ i ∈ Finset.range k, w (iter f s i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [walk_succ, Finset.sum_range_succ, ih]

theorem walk_pos_iff (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    0 < walkSum f w s k ↔ ∃ i, i < k ∧ 0 < w (iter f s i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [walk_succ]
    constructor
    · intro h
      by_cases hlast : 0 < w (iter f s k)
      · exact ⟨k, by omega, hlast⟩
      · obtain ⟨i, hi, hw⟩ := ih.mp (by omega)
        exact ⟨i, by omega, hw⟩
    · rintro ⟨i, hi, hw⟩
      by_cases he : i = k
      · subst i; omega
      · have hk : i < k := by omega
        have hh := ih.mpr ⟨i, hk, hw⟩
        omega

theorem walk_add_weights (f : V → V) (w z : V → ℕ) (s : V) (k : ℕ) :
    walkSum f (fun v => w v + z v) s k = walkSum f w s k + walkSum f z s k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [walk_succ, ih]; omega

theorem walk_sum_weights {I : Type*} (f : V → V) (S : Finset I)
    (w : I → V → ℕ) (s : V) (k : ℕ) :
    walkSum f (fun v => ∑ u ∈ S, w u v) s k =
      ∑ u ∈ S, walkSum f (w u) s k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [walk_succ, ih, Finset.sum_add_distrib]

variable [DecidableEq V]

/-- Point indicator: first argument is the label being counted. -/
def hit (v u : V) : ℕ := if u = v then 1 else 0

theorem hit_pos {v u : V} : 0 < hit v u ↔ u = v := by
  by_cases h : u = v <;> simp [hit, h]

def visits (f : V → V) (s : V) (k : ℕ) (v : V) : ℕ := walkSum f (hit v) s k

theorem visits_pos_iff (f : V → V) (s : V) (k : ℕ) (v : V) :
    0 < visits f s k v ↔ ∃ i, i < k ∧ iter f s i = v := by
  simp only [visits, walk_pos_iff, hit_pos]

theorem visits_unique (f : V → V) (s v : V) (k i : ℕ)
    (hi : i < k) (he : iter f s i = v)
    (hu : ∀ j, j < k → iter f s j = v → j = i) : visits f s k v = 1 := by
  rw [visits, walk_range]
  calc
    (∑ j ∈ Finset.range k, hit v (iter f s j)) = hit v (iter f s i) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        have hne : iter f s j ≠ v := fun h => hji (hu j (Finset.mem_range.mp hj) h)
        simp [hit, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hi))
    _ = 1 := by simp [hit, he]

/-- A preimage indicator is the sum of indicators of its possible inputs. -/
theorem preimage_indicator [Fintype V] (f : V → V) (v z : V) :
    hit v (f z) = ∑ u : V, if f u = v then hit u z else 0 := by
  classical
  symm
  calc
    (∑ u : V, if f u = v then hit u z else 0) =
        (if f z = v then hit z z else 0) := by
      apply Finset.sum_eq_single z
      · intro u _ huz
        have hzu : z ≠ u := Ne.symm huz
        by_cases hh : f u = v <;> simp [hh, hit, hzu]
      · intro hz
        exact False.elim (hz (Finset.mem_univ z))
    _ = hit v (f z) := by simp [hit]

theorem walk_indicator_sum [Fintype V] (f : V → V) (w : V → ℕ) (s : V) (k : ℕ) :
    walkSum f w s k = ∑ u : V, w u * visits f s k u := by
  classical
  induction k with
  | zero => simp [visits]
  | succ k ih =>
    simp only [walk_succ, visits, Nat.mul_add, Finset.sum_add_distrib]
    have hh : (∑ u : V, w u * hit u (iter f s k)) = w (iter f s k) := by
      calc
        (∑ u : V, w u * hit u (iter f s k)) =
            w (iter f s k) * hit (iter f s k) (iter f s k) := by
          apply Finset.sum_eq_single (iter f s k)
          · intro u _ hu; simp [hit, Ne.symm hu]
          · intro hu; exact False.elim (hu (Finset.mem_univ _))
        _ = _ := by simp [hit]
    rw [hh]
    -- `visits` was unfolded in the goal; unfold it in the induction hypothesis too.
    simpa only [visits] using congrArg (fun x : ℕ => x + w (iter f s k)) ih

end IndexedRing
