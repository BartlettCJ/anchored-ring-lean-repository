import IndexedRing.Walk

/-! Exact exchange operations on actual finite deterministic prefixes.
    A prefix is nonempty by construction. Its length is `extra + 1` labels.
    Its complete segment appends T more labels, not T additional prefixes. -/
namespace IndexedRing
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

structure Prefix (V : Type*) where
  start : V
  extra : ℕ
  deriving DecidableEq

abbrev Family (V : Type*) := List (Prefix V)

def plen (p : Prefix V) : ℕ := p.extra+1
def lastLabel (f : V → V) (p : Prefix V) : V := iter f p.start p.extra
def prefixHist (f : V → V) (p : Prefix V) (v : V) : ℕ :=
  visits f p.start (plen p) v
def inventory (f : V → V) (T : ℕ) (p : Prefix V) (v : V) : ℕ :=
  visits f p.start (plen p+T) v
def tailHist (f : V → V) (T : ℕ) (p : Prefix V) (v : V) : ℕ :=
  visits f (f (lastLabel f p)) T v

def mass {A : Type*} : List A → (A → ℕ) → ℕ
  | [], _ => 0
  | a::F, w => w a + mass F w

@[simp] theorem mass_nil {A : Type*} (w : A → ℕ) : mass [] w = 0 := rfl
@[simp] theorem mass_cons {A : Type*} (a : A) (F : List A) (w : A → ℕ) :
    mass (a::F) w = w a + mass F w := rfl

theorem mass_congr {A : Type*} (F : List A) (w z : A → ℕ)
    (h : ∀ a ∈ F, w a = z a) : mass F w = mass F z := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    simp only [mass_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem mass_add {A : Type*} (F : List A) (w z : A → ℕ) :
    mass F (fun a => w a + z a) = mass F w + mass F z := by
  induction F with
  | nil => simp
  | cons a F ih => simp only [mass_cons, ih]; omega

theorem mass_const {A : Type*} (F : List A) (c : ℕ) :
    mass F (fun _ => c) = F.length * c := by
  induction F with
  | nil => simp
  | cons a F ih =>
    rw [mass_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem mass_sum {A I : Type*} (F : List A) (S : Finset I) (w : I → A → ℕ) :
    mass F (fun a => ∑ i ∈ S, w i a) = ∑ i ∈ S, mass F (w i) := by
  induction F with
  | nil => simp
  | cons a F ih => simp only [mass_cons, ih, Finset.sum_add_distrib]

theorem mass_pos_iff {A : Type*} (F : List A) (w : A → ℕ) :
    0 < mass F w ↔ ∃ a ∈ F, 0 < w a := by
  induction F with
  | nil => simp
  | cons a F ih =>
    simp only [mass_cons, List.mem_cons]
    constructor
    · intro h
      by_cases ha : 0 < w a
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨b, hb, hw⟩ := ih.mp (by omega)
        exact ⟨b, Or.inr hb, hw⟩
    · rintro ⟨b, hb | hb, hw⟩
      · subst b; omega
      · have h := ih.mpr ⟨b, hb, hw⟩; omega

theorem mass_le_of_pointwise {A : Type*} (F : List A) (w z : A → ℕ)
    (h : ∀ a ∈ F, w a ≤ z a) : mass F w ≤ mass F z := by
  induction F with
  | nil => simp
  | cons a F ih =>
    simp only [mass_cons]
    have ha := h a (by simp)
    have hF := ih (fun b hb => h b (by simp [hb]))
    omega

/-- Pull one chosen occurrence out of a list, retaining all additive statistics.
    The equality holds for every natural-valued weight, so duplicate prefixes
    are counted by multiplicity, not identified. -/
theorem extract_one {A : Type*} {F : List A} {p : A} (hp : p ∈ F) :
    ∃ R : List A, (∀ w : A → ℕ, mass F w = w p + mass R w) ∧
      (∀ a ∈ R, a ∈ F) := by
  induction F with
  | nil => simp at hp
  | cons a F ih =>
    rcases List.mem_cons.mp hp with he | he
    · subst a
      exact ⟨F, fun _ => rfl, fun b hb => List.mem_cons.mpr (Or.inr hb)⟩
    · obtain ⟨R, hR, hm⟩ := ih he
      refine ⟨a::R, ?_, ?_⟩
      · intro w; simp only [mass_cons, hR w]; omega
      · intro b hb
        rcases List.mem_cons.mp hb with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (hm b h))

def pre (f : V → V) (F : Family V) (v : V) : ℕ := mass F (fun p => prefixHist f p v)
def inv (f : V → V) (T : ℕ) (F : Family V) (v : V) : ℕ := mass F (fun p => inventory f T p v)
def tailMass (f : V → V) (T : ℕ) (F : Family V) (v : V) : ℕ := mass F (fun p => tailHist f T p v)
def starts (F : Family V) (v : V) : ℕ := mass F (fun p => hit v p.start)
def meets (f : V → V) (d : V → ℕ) (F : Family V) : Prop := ∀ v, d v ≤ pre f F v
def dom (f : V → V) (T : ℕ) (G F : Family V) : Prop := ∀ v, inv f T G v ≤ inv f T F v

/-- Full segment length plus one per prefix. This strictly decreases even in
    the cost-neutral merge at distance T+1. No lexicographic API is needed. -/
def score (T : ℕ) (F : Family V) : ℕ := mass F (fun p => plen p + T + 1)
def Minimal (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V) : Prop :=
  ∀ G : Family V, meets f d G → dom f T G F → G.length ≤ F.length → score T F ≤ score T G

theorem exists_minimal (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hF : meets f d F) : ∃ G, meets f d G ∧ dom f T G F ∧ G.length ≤ F.length ∧ Minimal f T d G := by
  classical
  let P : ℕ → Prop := fun k => ∃ G : Family V,
    meets f d G ∧ dom f T G F ∧ G.length ≤ F.length ∧ score T G = k
  have hex : ∃ k, P k := ⟨score T F, F, hF, fun _ => le_rfl, le_rfl, rfl⟩
  obtain ⟨G, hg, hd, hlen, hscore⟩ := Nat.find_spec hex
  refine ⟨G, hg, hd, hlen, ?_⟩
  intro H hH hdom hlength
  have hP : P (score T H) :=
    ⟨H, hH, fun v => (hdom v).trans (hd v), hlength.trans hlen, rfl⟩
  rw [hscore]
  exact Nat.find_min' hex hP

theorem inventory_split (f : V → V) (T : ℕ) (p : Prefix V) (v : V) :
    inventory f T p v = prefixHist f p v + tailHist f T p v := by
  simp only [inventory, prefixHist, tailHist, visits, walk_add, plen, iter_succ, lastLabel]

theorem family_split (f : V → V) (T : ℕ) (F : Family V) (v : V) :
    inv f T F v = pre f F v + tailMass f T F v := by
  unfold inv pre tailMass
  calc
    mass F (fun p => inventory f T p v) =
        mass F (fun p => prefixHist f p v + tailHist f T p v) :=
      mass_congr _ _ _ (fun p _ => inventory_split f T p v)
    _ = _ := mass_add _ _ _

theorem prefix_start_positive (f : V → V) (p : Prefix V) :
    0 < prefixHist f p p.start := by
  exact (visits_pos_iff f p.start (plen p) p.start).mpr ⟨0, by simp [plen], rfl⟩

theorem prefix_end_positive (f : V → V) (p : Prefix V) :
    0 < prefixHist f p (lastLabel f p) := by
  exact (visits_pos_iff f p.start (plen p) (lastLabel f p)).mpr
    ⟨p.extra, by simp [plen], rfl⟩

-- Removing the first prefix label: a singleton disappears, not a zero-length prefix.
def trimFront (f : V → V) (p : Prefix V) : Family V :=
  match p.extra with
  | 0 => []
  | k+1 => [⟨f p.start, k⟩]

-- Removing the last prefix label keeps a T-label tail after the new endpoint.
def trimBack (p : Prefix V) : Family V :=
  match p.extra with
  | 0 => []
  | k+1 => [⟨p.start, k⟩]

theorem front_pre (f : V → V) (p : Prefix V) (v : V) :
    prefixHist f p v = pre f (trimFront f p) v + hit v p.start := by
  rcases p with ⟨s,k⟩
  cases k with
  | zero => simp [prefixHist, plen, trimFront, pre, visits]
  | succ k =>
    simp only [prefixHist, plen, trimFront, pre, mass_cons, mass_nil, visits, Nat.add_zero]
    rw [walk_head]
    omega

theorem back_pre (f : V → V) (p : Prefix V) (v : V) :
    prefixHist f p v = pre f (trimBack p) v + hit v (lastLabel f p) := by
  rcases p with ⟨s,k⟩
  cases k with
  | zero => simp [prefixHist, plen, trimBack, pre, visits, lastLabel]
  | succ k => simp [prefixHist, plen, trimBack, pre, visits, lastLabel]

theorem front_inv_le (f : V → V) (T : ℕ) (p : Prefix V) (v : V) :
    inv f T (trimFront f p) v ≤ inventory f T p v := by
  rcases p with ⟨s,k⟩
  cases k with
  | zero => simp [trimFront, inv]
  | succ k =>
    simp only [trimFront, inv, mass_cons, mass_nil, Nat.add_zero, inventory, visits, plen]
    have hh : k+1+1+T = (k+1+T)+1 := by omega
    rw [hh, walk_head]
    omega

theorem back_inv_le (f : V → V) (T : ℕ) (p : Prefix V) (v : V) :
    inv f T (trimBack p) v ≤ inventory f T p v := by
  rcases p with ⟨s,k⟩
  cases k with
  | zero => simp [trimBack, inv]
  | succ k =>
    simp only [trimBack, inv, mass_cons, mass_nil, Nat.add_zero, inventory, visits, plen]
    apply walk_mono_length
    omega

theorem front_score (f : V → V) (T : ℕ) (p : Prefix V) :
    score T (trimFront f p) < plen p+T+1 := by
  rcases p with ⟨s,k⟩; cases k <;> simp [trimFront, score, plen] <;> omega

theorem back_score (T : ℕ) (p : Prefix V) :
    score T (trimBack p) < plen p+T+1 := by
  rcases p with ⟨s,k⟩; cases k <;> simp [trimBack, score, plen] <;> omega

theorem mass_append {A : Type*} (F G : List A) (w : A → ℕ) :
    mass (F++G) w = mass F w+mass G w := by
  induction F with
  | nil => simp
  | cons a F ih => simp [ih, Nat.add_assoc]

/-- In a minimal feasible family every first and last prefix label is tight.
    This is stronger than just saying that the number of starts is minimal. -/
theorem minimal_endpoints_tight (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hm : meets f d F) (hmin : Minimal f T d F) (p : Prefix V) (hp : p ∈ F) :
    pre f F p.start = d p.start ∧ pre f F (lastLabel f p) = d (lastLabel f p) := by
  obtain ⟨R, hR, _⟩ := extract_one hp
  have trim_tight (A : Family V) (v : V)
      (hpre : ∀ u, prefixHist f p u = pre f A u + hit u v)
      (hinv : ∀ u, inv f T A u ≤ inventory f T p u)
      (hs : score T A < plen p+T+1) (hlenA : A.length ≤ 1) : pre f F v = d v := by
    by_contra hne
    have hstrict : d v < pre f F v := by have := hm v; omega
    let G := A++R
    have hG : meets f d G := by
      intro u
      have hf := hm u
      have hdec : pre f F u = pre f G u + hit u v := by
        have h := hR (fun q => prefixHist f q u)
        simp only [pre, G, mass_append] at *
        rw [hpre u] at h
        omega
      by_cases hv : v = u
      · subst u; simp [hit] at hdec; omega
      · simp [hit, hv] at hdec; omega
    have hdom : dom f T G F := by
      intro u
      have h := hR (fun q => inventory f T q u)
      have hle := hinv u
      simp only [inv, G, mass_append] at *
      omega
    have hlenG : G.length ≤ F.length := by
      have hh := hR (fun _ => 1)
      simp [mass_const] at hh
      simp only [G, List.length_append]
      omega
    have hbad := hmin G hG hdom hlenG
    have h := hR (fun q => plen q+T+1)
    simp only [score, G, mass_append] at *
    omega
  have hfront : (trimFront f p).length ≤ 1 := by
    rcases p with ⟨s,k⟩; cases k <;> simp [trimFront]
  have hback : (trimBack p).length ≤ 1 := by
    rcases p with ⟨s,k⟩; cases k <;> simp [trimBack]
  exact ⟨trim_tight _ _ (front_pre f p) (front_inv_le f T p) (front_score f T p) hfront,
    trim_tight _ _ (back_pre f p) (back_inv_le f T p) (back_score T p) hback⟩

theorem minimal_start_demand (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hm : meets f d F) (hmin : Minimal f T d F) (p : Prefix V) (hp : p ∈ F) :
    0 < d p.start := by
  have ht := (minimal_endpoints_tight f T d F hm hmin p hp).1
  have hh : 0 < pre f F p.start := (mass_pos_iff F _).mpr ⟨p,hp,prefix_start_positive f p⟩
  omega

theorem minimal_end_demand (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hm : meets f d F) (hmin : Minimal f T d F) (p : Prefix V) (hp : p ∈ F) :
    0 < d (lastLabel f p) := by
  have ht := (minimal_endpoints_tight f T d F hm hmin p hp).2
  have hh : 0 < pre f F (lastLabel f p) :=
    (mass_pos_iff F _).mpr ⟨p,hp,prefix_end_positive f p⟩
  omega

/-- The merged prefix follows p, a positive connector, then q. -/
def merge (p q : Prefix V) (j : ℕ) : Prefix V := ⟨p.start,p.extra+j+q.extra⟩

theorem merge_pre_ge (f : V → V) (p q : Prefix V) (j : ℕ) (hj : 0 < j)
    (h : iter f (lastLabel f p) j = q.start) (v : V) :
    prefixHist f p v + prefixHist f q v ≤ prefixHist f (merge p q j) v := by
  have hs : iter f p.start (p.extra+j) = q.start := by
    rw [iter_add]; exact h
  have hl : plen (merge p q j) = (p.extra+j)+plen q := by simp [plen, merge] <;> omega
  unfold prefixHist visits
  rw [hl, walk_add f (hit v) (merge p q j).start (p.extra+j) (plen q)]
  -- simplify the start of the merged walk before applying the connector identity.
  change walkSum f (hit v) p.start (plen p) + walkSum f (hit v) q.start (plen q) ≤
    walkSum f (hit v) p.start (p.extra+j) +
      walkSum f (hit v) (iter f p.start (p.extra+j)) (plen q)
  rw [hs]
  have hle := walk_mono_length f (hit v) p.start (a := plen p) (b := p.extra+j) (by simp [plen] <;> omega)
  omega

theorem merge_inv_le (f : V → V) (T : ℕ) (p q : Prefix V) (j : ℕ)
    (hj : j ≤ T+1) (h : iter f (lastLabel f p) j = q.start) (v : V) :
    inventory f T (merge p q j) v ≤ inventory f T p v + inventory f T q v := by
  have hs : iter f p.start (p.extra+j) = q.start := by
    rw [iter_add]; exact h
  have hl : plen (merge p q j)+T = (p.extra+j)+(plen q+T) := by simp [plen, merge] <;> omega
  unfold inventory visits
  rw [hl, walk_add f (hit v) (merge p q j).start (p.extra+j) (plen q+T)]
  change walkSum f (hit v) p.start (p.extra+j) +
      walkSum f (hit v) (iter f p.start (p.extra+j)) (plen q+T) ≤
    walkSum f (hit v) p.start (plen p+T) + walkSum f (hit v) q.start (plen q+T)
  rw [hs]
  have hle := walk_mono_length f (hit v) p.start (a := p.extra+j) (b := plen p+T) (by simp [plen] <;> omega)
  omega

/-- This uses two occurrences, including when p and q have equal descriptions. -/
theorem no_merge (f : V → V) (T : ℕ) (d : V → ℕ) (F : Family V)
    (hm : meets f d F) (hmin : Minimal f T d F) (p q : Prefix V) (R : Family V)
    (hR : ∀ w : Prefix V → ℕ, mass F w = w p + w q + mass R w)
    (j : ℕ) (hj : 0 < j) (hT : j ≤ T+1) (hc : iter f (lastLabel f p) j = q.start) : False := by
  let G := merge p q j :: R
  have hG : meets f d G := by
    intro v
    have h := hR (fun p => prefixHist f p v)
    have hd := hm v
    have he := merge_pre_ge f p q j hj hc v
    simp only [pre, G, mass_cons] at *
    omega
  have hd : dom f T G F := by
    intro v
    have h := hR (fun p => inventory f T p v)
    have he := merge_inv_le f T p q j hT hc v
    simp only [inv, G, mass_cons] at *
    omega
  have hlenG : G.length ≤ F.length := by
    have hh := hR (fun _ => 1)
    simp [mass_const] at hh
    simp only [G,List.length_cons]
    omega
  have hbad := hmin G hG hd hlenG
  have h := hR (fun p => plen p+T+1)
  simp only [score, G, mass_cons, plen, merge] at *
  omega

end IndexedRing
