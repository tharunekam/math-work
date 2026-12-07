import SignedValuationLevel
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The valuation uses Mathlib's multiplicative convention. A deeper difference
has a strictly smaller value. No assumption of discrete value group or finite
residue field is needed. -/

open scoped Classical BigOperators
namespace Erdos132.SignedKrullLevel
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
variable (v : Valuation K G)

abbrev Residue := IsLocalRing.ResidueField v.valuationSubring

noncomputable def red : v.valuationSubring →+* Residue v := IsLocalRing.residue _

def parent (e x : K) : Set K := {y | v (y-x) ≤ v e}

theorem self_mem (e x : K) : x∈parent v e x := by simp [parent]

theorem parent_eq (e x y : K) : parent v e y = parent v e x ↔ v (y-x)≤v e := by
  constructor
  · intro h
    exact h ▸ self_mem v e y
  · intro h
    have rev : v (x-y)≤v e := (v.map_sub_swap x y).trans_le h
    ext z
    change v (z-y)≤v e ↔ v (z-x)≤v e
    constructor
    · intro hy
      rw [show z-x=(z-y)+(y-x) by ring]
      exact v.map_add_le hy h
    · intro hx
      rw [show z-y=(z-x)+(x-y) by ring]
      exact v.map_add_le hx rev

noncomputable def origin (p : Set K) : K := if h : p.Nonempty then h.choose else 0

theorem origin_mem (e x : K) : origin (parent v e x)∈parent v e x := by
  have h : (parent v e x).Nonempty := ⟨x,self_mem v e x⟩
  simpa only [origin,dif_pos h] using h.choose_spec

noncomputable def normalized (e : K) (ne : e≠0) (u : K) (hu : v u≤v e) : v.valuationSubring :=
  ⟨u/e,by rw [v.mem_valuationSubring_iff,v.map_div,div_le_one₀ (v.pos_iff.mpr ne)]; exact hu⟩

noncomputable def displacement (e : K) (ne : e≠0) (u : K) (hu : v u≤v e) : Residue v :=
  red v (normalized v e ne u hu)

theorem displacement_zero (e : K) (ne : e≠0) (u : K) (hu : v u≤v e) :
    displacement v e ne u hu=0 ↔ v u<v e := by
  rw [displacement,red,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  change v (u/e)<1 ↔ _
  rw [v.map_div,div_lt_one₀ (v.pos_iff.mpr ne)]

private theorem in_ball (e x : K) : v (x-origin (parent v e x))≤v e := by
  rw [v.map_sub_swap]
  exact origin_mem v e x

noncomputable def digit (e : K) (ne : e≠0) (x : K) : Residue v :=
  displacement v e ne (x-origin (parent v e x)) (in_ball v e x)

theorem digits_sub (e : K) (ne : e≠0) (x y : K) (h : v (y-x)≤v e) :
    digit v e ne y-digit v e ne x=displacement v e ne (y-x) h := by
  have parents := (parent_eq v e x y).mpr h
  let Y := normalized v e ne (y-origin (parent v e y)) (in_ball v e y)
  let X := normalized v e ne (x-origin (parent v e x)) (in_ball v e x)
  have integral : Y-X=normalized v e ne (y-x) h := by
    apply Subtype.ext
    change (y-origin (parent v e y))/e - (x-origin (parent v e x))/e=(y-x)/e
    rw [parents]
    ring
  change red v Y-red v X=red v _
  rw [←map_sub,integral]

theorem same_child (e : K) (ne : e≠0) (x y : K) :
    parent v e y=parent v e x ∧ digit v e ne y=digit v e ne x ↔ v (y-x)<v e := by
  rw [parent_eq]
  constructor
  · rintro ⟨h,eq⟩
    apply (displacement_zero v e ne _ h).mp
    rw [←digits_sub v e ne x y h,eq,sub_self]
  · intro h
    refine ⟨h.le,sub_eq_zero.mp ?_⟩
    rw [digits_sub v e ne x y h.le]
    exact (displacement_zero v e ne _ h.le).mpr h

/-- The quotient of an actual equal-length displacement by its chosen reference
is represented by an integral element specializing to either sign. The
multiplicative form remains meaningful without choosing a quotient proof. -/
def SignedRatio (u w : K) : Prop :=
  ∃ a : v.valuationSubring, (a:K)*w=u ∧ (red v a=1 ∨ red v a= -1)

theorem ratio_value {u w : K} (r : SignedRatio v u w) : v u=v w := by
  obtain ⟨a,eq,sgn⟩ := r
  have nz : red v a≠0 := by rcases sgn with h|h <;> simp [h]
  have notLt : ¬v (a:K)<1 := by
    intro small
    apply nz
    exact (IsLocalRing.residue_eq_zero_iff a).mpr (v.mem_maximalIdeal_iff.mpr small)
  have cap : v (a:K)≤1 := (v.mem_valuationSubring_iff _).mp a.property
  have unit : v (a:K)=1 := le_antisymm cap (le_of_not_gt notLt)
  rw [←eq,map_mul,unit,one_mul]

theorem ratio_residue (e : K) (ne : e≠0) {u w : K} (r : SignedRatio v u w) (hw : v w≤v e) :
    let hu := (ratio_value v r).trans_le hw
    displacement v e ne u hu=displacement v e ne w hw ∨
      displacement v e ne u hu= -displacement v e ne w hw := by
  dsimp only
  obtain ⟨a,eq,sgn⟩ := r
  have eqn (h : v u≤v e) : normalized v e ne u h=a*normalized v e ne w hw := by
    apply Subtype.ext
    change u/e=(a:K)*(w/e)
    rw [←eq]
    ring
  unfold displacement
  rw [eqn,map_mul]
  rcases sgn with h|h
  · left; rw [h,one_mul]
  · right; rw [h,neg_one_mul]

/-- The signed step for a physical color is independent of the parent.
The same theorem can be applied with every fixed nonzero reference e at the
chosen level, so the different banks use the same coordinate origin rule. -/
theorem actual_signed_bank {e w : K} (ne : e≠0) (grade : v w=v e)
    (x y : K) (signed : SignedRatio v (y-x) w) :
    parent v e y=parent v e x ∧
      (digit v e ne y-digit v e ne x=displacement v e ne w grade.le ∨
       digit v e ne y-digit v e ne x= -displacement v e ne w grade.le) := by
  have h := (ratio_value v signed).trans_le grade.le
  refine ⟨(parent_eq v e x y).mpr h,?_⟩
  rw [digits_sub v e ne x y h]
  exact ratio_residue v e ne signed grade.le

/-- At the deepest actual nonzero level each child contains at most one
site, so all its realized labels have unordered multiplicity at most n. -/
theorem deepest_color {D : Type*} (S : Finset K) (color : K→K→D) (d : D)
    (e : K) (ne : e≠0)
    (deep : ∀ x∈S,∀ y∈S,y≠x → v e≤v (y-x))
    (signed : ∀ x∈S,∀ y∈S,y≠x → color x y=d → SignedRatio v (y-x) e)
    (m : ℕ) (count : 2*m=∑ x∈S,(SignedValuationLevel.neighbors S color d x).card) : m≤S.card := by
  apply SignedValuationLevel.deepest_rare S color d (parent v e) (digit v e ne)
    (displacement v e ne e le_rfl) _ _ m count
  · intro x hx y hy pe de
    by_contra diff
    have less := (same_child v e ne x y).mp ⟨pe.symm,de.symm⟩
    exact (not_lt_of_ge (deep x hx y hy (Ne.symm diff))) less
  · intro x hx y hy diff c
    exact actual_signed_bank v ne rfl x y (signed x hx y hy diff c)

end Erdos132.SignedKrullLevel

#print axioms Erdos132.SignedKrullLevel.same_child
#print axioms Erdos132.SignedKrullLevel.ratio_value
#print axioms Erdos132.SignedKrullLevel.actual_signed_bank
#print axioms Erdos132.SignedKrullLevel.deepest_color
