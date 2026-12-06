import Mathlib

/-! Localizing disjoint empty coordinate faces with bounded vertex incidence.
`none` denotes a moving coordinate. A prism supplies either the opposite
parallel face or a face obtained by exchanging one moving coordinate. -/

namespace MathFleet.W58.FaceLocalization

abbrev Face (I : Type*) := I → Option Bool
abbrev Vertex (I : Type*) := I → Bool

section

variable {I : Type*} [Fintype I] [DecidableEq I]

def moving (f : Face I) : Finset I := Finset.univ.filter fun i => f i = none

def gap (f g : Face I) : Finset I :=
  Finset.univ.filter fun i => f i ≠ none ∧ g i ≠ none ∧ f i ≠ g i

def Separate (f g : Face I) : Prop := ∀ i, f i = none → g i ≠ none

def Through (f : Face I) (x : Vertex I) : Prop := ∀ i, f i = none ∨ f i = some (x i)

noncomputable def incident (E : Finset (Face I)) (x : Vertex I) : Finset (Face I) := by
  classical
  exact E.filter fun f => Through f x

def far (f g : Face I) (i : I) : Bool := (f i).getD (!(g i).getD false)

def cross (f : Face I) (r a : I) (b : Bool) : Face I :=
  Function.update (Function.update f r none) a (some b)

/-- Every prism through a selected face has a second selected face. -/
def HasPartners (E : Finset (Face I)) : Prop :=
  ∀ f ∈ E, ∀ (r : I) (v : Bool), f r = some v →
    Function.update f r (some (!v)) ∈ E ∨
    ∃ (a : I) (b : Bool), f a = none ∧ cross f r a b ∈ E

omit [DecidableEq I] in
@[simp] theorem in_gap (f g : Face I) (i : I) :
    i ∈ gap f g ↔ f i ≠ none ∧ g i ≠ none ∧ f i ≠ g i := by simp [gap]

omit [Fintype I] [DecidableEq I] in
private theorem far_contains (f g : Face I) : Through f (far f g) := by
  intro i
  cases hf : f i with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (by simp [far, hf])

private theorem opposite_eq {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem gap_decreases (f g h : Face I) (r : I) (hr : r ∈ gap f g)
    (hsub : ∀ i ∈ gap h g, i ≠ r ∧ i ∈ gap f g) :
    (gap h g).card < (gap f g).card := by
  have hs : gap h g ⊆ (gap f g).erase r := by
    intro i hi
    exact Finset.mem_erase.mpr (hsub i hi)
  exact lt_of_le_of_lt (Finset.card_le_card hs) (Finset.card_erase_lt_of_mem hr)

theorem prism_step (E : Finset (Face I)) (hp : HasPartners E) (f g : Face I)
    (hf : f ∈ E) (hsep : Separate f g)
    (hmin : ∀ q ∈ E, Separate q g → (gap f g).card ≤ (gap q g).card)
    (r : I) (hr : r ∈ gap f g) :
    ∃ q ∈ E, Through q (far f g) ∧ q r = none ∧
      (∀ j ∈ gap f g, j ≠ r → q j ≠ none) ∧ Separate q g ∧
      ∃ (a : I) (b : Bool), f a = none ∧ q = cross f r a b ∧ g a ≠ some b := by
  obtain ⟨hfr, hgr, hne⟩ := (in_gap f g r).mp hr
  obtain ⟨v, hv⟩ : ∃ v, f r = some v := by cases e : f r <;> simp_all
  obtain ⟨w, hw⟩ : ∃ w, g r = some w := by cases e : g r <;> simp_all
  have hvw : v ≠ w := by intro he; exact hne (hv.trans ((congrArg some he).trans hw.symm))
  rcases hp f hf r v hv with hpar | ⟨a,b,ha,hs⟩
  · let q := Function.update f r (some (!v))
    have sep : Separate q g := by
      intro j hj
      by_cases h : j = r
      · subst j
        exact hgr
      · exact hsep j (by simpa [q, Function.update_of_ne h] using hj)
    have dec : (gap q g).card < (gap f g).card := by
      apply gap_decreases f g q r hr
      intro j hj
      obtain ⟨hqj, hgj, hdj⟩ := (in_gap q g j).mp hj
      have h : j ≠ r := by
        intro he
        subst j
        exact hdj (by simp [q, hw, opposite_eq hvw])
      exact ⟨h, (in_gap f g j).mpr
        ⟨by simpa [q, Function.update_of_ne h] using hqj, hgj,
         by simpa [q, Function.update_of_ne h] using hdj⟩⟩
    exact (Nat.not_le_of_lt dec (hmin q hpar sep)).elim
  · let q := cross f r a b
    have har : a ≠ r := by intro h; exact hfr (h ▸ ha)
    have hga := hsep a ha
    have sep : Separate q g := by
      intro j hj
      by_cases hrj : j = r
      · subst j
        exact hgr
      by_cases haj : j = a
      · subst j
        exact hga
      exact hsep j (by simpa [q, cross, Function.update_of_ne hrj, Function.update_of_ne haj] using hj)
    have hab : g a ≠ some b := by
      intro hmatch
      have dec : (gap q g).card < (gap f g).card := by
        apply gap_decreases f g q r hr
        intro j hj
        obtain ⟨hqj, hgj, hdj⟩ := (in_gap q g j).mp hj
        have hrj : j ≠ r := by
          intro he
          subst j
          exact hqj (by simp [q,cross,Function.update_of_ne har.symm])
        have haj : j ≠ a := by
          intro he
          subst j
          exact hdj (by simp [q,cross,hmatch])
        exact ⟨hrj, (in_gap f g j).mpr
          ⟨by simpa [q,cross,Function.update_of_ne haj,Function.update_of_ne hrj] using hqj, hgj,
           by simpa [q,cross,Function.update_of_ne haj,Function.update_of_ne hrj] using hdj⟩⟩
      exact Nat.not_le_of_lt dec (hmin q hs sep)
    have hfar : far f g a = b := by
      obtain ⟨w, hw⟩ : ∃ w, g a = some w := by cases he : g a <;> simp_all
      have hwb : w ≠ b := by intro h; exact hab (hw.trans (congrArg some h))
      simp [far, ha, hw, opposite_eq hwb]
    refine ⟨q, hs, ?_, ?_, ?_, sep, a, b, ha, rfl, hab⟩
    · intro j
      by_cases haj : j = a
      · subst j
        exact Or.inr (by simp [q,cross,hfar])
      by_cases hrj : j = r
      · subst j
        exact Or.inl (by simp [q,cross,Function.update_of_ne har.symm])
      simpa [q,cross,Function.update_of_ne haj,Function.update_of_ne hrj] using far_contains f g j
    · simp [q,cross,Function.update_of_ne har.symm]
    · intro j hj hrj
      have hfj := ((in_gap f g j).mp hj).1
      have haj : j ≠ a := by intro hh; apply hfj; simpa only [hh] using ha
      simpa [q,cross,Function.update_of_ne haj,Function.update_of_ne hrj] using hfj

noncomputable def cornerClass (E : Finset (Face I)) (f g : Face I) : Finset (Face I) := by
  classical
  exact (incident E (far f g)).filter fun q => Separate q g

/-- The root and all forced partners have moving sets disjoint from g. -/
theorem min_corner_count (E : Finset (Face I)) (hp : HasPartners E) (f g : Face I)
    (hE : f ∈ E) (hs : Separate f g)
    (hmin : ∀ q ∈ E, Separate q g → (gap f g).card ≤ (gap q g).card) :
    (gap f g).card + 1 ≤ (cornerClass E f g).card := by
  classical
  let pick (r : I) := if h : r ∈ gap f g then
    Classical.choose (prism_step E hp f g hE hs hmin r h) else f
  have spec (r : I) (h : r ∈ gap f g) :
      pick r ∈ cornerClass E f g ∧ pick r r = none ∧
      ∀ j ∈ gap f g, j ≠ r → pick r j ≠ none := by
    have hstep := Classical.choose_spec (prism_step E hp f g hE hs hmin r h)
    simp only [pick, dif_pos h]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hstep.1,hstep.2.1⟩,
      hstep.2.2.2.2.1⟩, hstep.2.2.1, hstep.2.2.2.1⟩
  let C := cornerClass E f g
  have hroot : f ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hE,far_contains f g⟩,hs⟩
  have hc : (gap f g).card ≤ (C.erase f).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro r hr
      obtain ⟨h1,h2,_⟩ := spec r hr
      have hn : pick r ≠ f := by
        intro he
        exact ((in_gap f g r).mp hr).1 ((congrFun he r).symm.trans h2)
      exact Finset.mem_erase.mpr ⟨hn, h1⟩
    · intro r hr t ht he
      by_contra hne
      exact (spec t ht).2.2 r hr hne ((congrFun he r).symm.trans (spec r hr).2.1)
  have herase := Finset.card_erase_add_one hroot
  change (gap f g).card + 1 ≤ C.card
  omega

/-- Keep the second face fixed and minimize the discrepancy count. -/
theorem closest_incidence (E : Finset (Face I)) (hp : HasPartners E)
    (g f₀ : Face I) (hf₀ : f₀ ∈ E) (hs₀ : Separate f₀ g) :
    ∃ f ∈ E, Separate f g ∧ (gap f g).card + 1 ≤ (incident E (far f g)).card := by
  classical
  let family := E.filter fun q => Separate q g
  have hn : family.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨hf₀,hs₀⟩⟩
  obtain ⟨f,hf,hm⟩ := family.exists_min_image (fun q => (gap q g).card) hn
  obtain ⟨hE,hs⟩ := Finset.mem_filter.mp hf
  have hmin (q : Face I) (hq : q ∈ E) (hsep : Separate q g) :=
    hm q (Finset.mem_filter.mpr ⟨hq,hsep⟩)
  have hsub : cornerClass E f g ⊆ incident E (far f g) :=
    fun _ h => (Finset.mem_filter.mp h).1
  exact ⟨f,hE,hs,(min_corner_count E hp f g hE hs hmin).trans (Finset.card_le_card hsub)⟩

/-- For squares with maximum incidence B, a disjoint-type witness spans
at most B+3 coordinates. The displayed form also covers B=0. -/
theorem square_span (E : Finset (Face I)) (hp : HasPartners E) (B : Nat)
    (hc : ∀ x, (incident E x).card ≤ B) (h2 : ∀ f ∈ E, (moving f).card = 2)
    (g f₀ : Face I) (hg : g ∈ E) (hf₀ : f₀ ∈ E) (hs₀ : Separate f₀ g) :
    ∃ f ∈ E, Separate f g ∧ ((moving f ∪ moving g) ∪ gap f g).card + 1 ≤ B + 4 := by
  obtain ⟨f,hf,hs,hd⟩ := closest_incidence E hp g f₀ hf₀ hs₀
  have h := hd.trans (hc _)
  have hfg := Finset.card_union_le (moving f) (moving g)
  have hspan := Finset.card_union_le (moving f ∪ moving g) (gap f g)
  have hf2 := h2 f hf
  have hg2 := h2 g hg
  exact ⟨f,hf,hs,by omega⟩

end

#print axioms closest_incidence
#print axioms square_span

end MathFleet.W58.FaceLocalization
