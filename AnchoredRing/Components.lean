import IndexedRing.Translation
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Quotient

/-! Construct the November component interface on the fibres of weak connectivity.
The equivalence relation and orbit-coalescence argument follow the finite
functional graph treatment in Return of the Ring (GraphKernel and Components). -/
namespace AnchoredRing.Graph

open Function IndexedRing

variable {V : Type*}

def weak (f : V → V) : Setoid V where
  r := Relation.EqvGen (fun x y => f x = y)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h g => Relation.EqvGen.trans _ _ _ h g⟩

abbrev Component (f : V → V) := Quotient (weak f)
def componentOf (f : V → V) (v : V) : Component f := Quotient.mk _ v
abbrev Vertex (f : V → V) (c : Component f) := {v // componentOf f v = c}

theorem component_next (f : V → V) (v : V) : componentOf f (f v) = componentOf f v :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl))

theorem component_iterate (f : V → V) (v : V) (n : ℕ) :
    componentOf f (f^[n] v) = componentOf f v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', component_next, ih]

def next (f : V → V) (c : Component f) (v : Vertex f c) : Vertex f c :=
  ⟨f v.val, (component_next f v.val).trans v.property⟩

private theorem local_iter (f : V → V) (c : Component f) (v : Vertex f c) (n : ℕ) :
    (iter (next f c) v n).val = f^[n] v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, iterate_succ_apply']
    exact congrArg f ih

private theorem coalesces (f : V → V) {u v : V} (h : (weak f).r u v) :
    ∃ i j : ℕ, f^[i] u = f^[j] v := by
  induction h with
  | rel u v huv => exact ⟨1, 0, huv⟩
  | refl u => exact ⟨0, 0, rfl⟩
  | symm u v _ ih =>
    obtain ⟨i,j,e⟩ := ih
    exact ⟨j,i,e.symm⟩
  | trans u v w _ _ ih₁ ih₂ =>
    obtain ⟨i,j,hij⟩ := ih₁
    obtain ⟨k,l,hkl⟩ := ih₂
    refine ⟨k+i,j+l,?_⟩
    rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.add_comm k j, iterate_add_apply,
      hkl, iterate_add_apply]

private theorem same_orbit (f : V → V) {a b : V} (ha : a ∈ periodicPts f)
    (hb : b ∈ periodicPts f) (h : componentOf f a = componentOf f b) :
    periodicOrbit f a = periodicOrbit f b := by
  obtain ⟨i,j,he⟩ := coalesces f (Quotient.exact h)
  rw [← periodicOrbit_apply_iterate_eq ha i, he, periodicOrbit_apply_iterate_eq hb j]

variable [Fintype V]

private theorem eventually_periodic (f : V → V) (v : V) :
    ∃ n : ℕ, f^[n] v ∈ periodicPts f := by
  obtain ⟨i,j,e,ne⟩ : ∃ i j : ℕ, f^[i] v = f^[j] v ∧ i ≠ j := by
    simpa [Function.Injective] using not_injective_infinite_finite (fun n : ℕ => f^[n] v)
  wlog h : i < j generalizing i j
  · exact this j i e.symm ne.symm (by omega)
  refine ⟨i, j-i, by omega, ?_⟩
  change f^[j-i] (f^[i] v) = f^[i] v
  rwa [← iterate_add_apply, Nat.sub_add_cancel h.le, eq_comm]

noncomputable def depth (f : V → V) (v : V) : ℕ := by
  classical exact Nat.find (eventually_periodic f v)

theorem depth_hits (f : V → V) (v : V) : f^[depth f v] v ∈ periodicPts f := by
  classical exact Nat.find_spec (eventually_periodic f v)

theorem depth_zero_iff (f : V → V) (v : V) : depth f v = 0 ↔ v ∈ periodicPts f := by
  classical exact Nat.find_eq_zero _

theorem depth_next (f : V → V) (v : V) : depth f (f v) = depth f v - 1 := by
  classical
  by_cases hv : v ∈ periodicPts f
  · obtain ⟨n,hn,hp⟩ := hv
    rw [(depth_zero_iff f v).mpr ⟨n,hn,hp⟩,
      (depth_zero_iff f (f v)).mpr ⟨n,hn,hp.apply⟩]
  · have hn : depth f v ≠ 0 := fun e => hv ((depth_zero_iff _ _).mp e)
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hhit := depth_hits f v
    rw [he, iterate_succ_apply] at hhit
    have upper : depth f (f v) ≤ n := Nat.find_min' (eventually_periodic f (f v)) hhit
    have lower : depth f v ≤ depth f (f v) + 1 :=
      Nat.find_min' (eventually_periodic f v) (by rw [iterate_succ_apply]; exact depth_hits f (f v))
    omega

noncomputable instance (f : V → V) (c : Component f) : Fintype (Vertex f c) :=
  Fintype.ofFinite _

omit [Fintype V] in
private theorem has_vertex (f : V → V) (c : Component f) : Nonempty (Vertex f c) := by
  induction c using Quotient.inductionOn with
  | h v => exact ⟨⟨v,rfl⟩⟩

/-- No component presentation is supplied. The period is that of the orbit
reached from a representative, and height is the maximum first-entry time. -/
noncomputable def componentData (f : V → V) (c : Component f) :
    IndexedRing.ComponentData (next f c) := by
  classical
  let start := (has_vertex f c).some
  let z := f^[depth f start.val] start.val
  have hz : z ∈ periodicPts f := depth_hits f _
  have hzc : componentOf f z = c := (component_iterate _ _ _).trans start.property
  have period_eq (a : Vertex f c) (ha : a.val ∈ periodicPts f) :
      minimalPeriod f a.val = minimalPeriod f z := by
    simpa using congrArg Cycle.length (same_orbit f ha hz (a.property.trans hzc.symm))
  refine {
    depth := fun v => depth f v.val
    height := Finset.univ.sup (fun v : Vertex f c => depth f v.val)
    period := minimalPeriod f z
    period_pos := minimalPeriod_pos_of_mem_periodicPts hz
    height_bound := fun v => Finset.le_sup (f := fun a : Vertex f c => depth f a.val)
      (Finset.mem_univ v)
    depth_step := fun v => depth_next f v.val
    lap_return := ?_
    lap_covers := ?_
    lap_distinct := ?_ }
  · intro a ha
    have hp := (depth_zero_iff f a.val).mp ha
    apply Subtype.ext
    rw [local_iter, ← period_eq a hp]
    exact isPeriodicPt_minimalPeriod _ _
  · intro a b ha hb
    have pa := (depth_zero_iff f a.val).mp ha
    have pb := (depth_zero_iff f b.val).mp hb
    have mem := self_mem_periodicOrbit pb
    rw [← same_orbit f pa pb (a.property.trans b.property.symm)] at mem
    obtain ⟨n,hn⟩ := (mem_periodicOrbit_iff pa).mp mem
    refine ⟨⟨n % minimalPeriod f a.val, ?_⟩, ?_⟩
    · rw [← period_eq a pa]
      exact Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts pa)
    · apply Subtype.ext
      rw [local_iter]
      exact iterate_mod_minimalPeriod_eq.trans hn
  · intro a i j ha he
    have pa := (depth_zero_iff f a.val).mp ha
    have hi := i.isLt.trans_eq (period_eq a pa).symm
    have hj := j.isLt.trans_eq (period_eq a pa).symm
    have eqv := congrArg Subtype.val he
    simp only [local_iter] at eqv
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod hi hj eqv)

/-- The November normal form on every actual component of every finite map. -/
theorem component_normal_form [DecidableEq V] (f : V → V) (c : Component f) (T : ℕ)
    (d : Vertex f c → ℕ) (F : Family (Vertex f c))
    (hT : HorizonOK (componentData f c) d T) (hF : meets (next f c) d F) :
    ∃ G, dom (next f c) T G F ∧ G.length ≤ F.length ∧ Normal (componentData f c) T d G :=
  coordinatewise_normal_form _ _ _ _ hT hF

/-- Exact inventory translation on each weak component, at the same horizon threshold. -/
theorem component_translation [DecidableEq V] (f : V → V) (c : Component f) (T : ℕ)
    (d m : Vertex f c → ℕ) (hT : HorizonOK (componentData f c) d T) (k : ℕ) :
    SegmentFeasible (next f c) (T + k * (componentData f c).period) d m ↔
    ∃ m₀, SegmentFeasible (next f c) T d m₀ ∧
      ∀ v, m v = m₀ v + increment (componentData f c) d k v :=
  inventory_translation _ _ _ _ hT k

end AnchoredRing.Graph
