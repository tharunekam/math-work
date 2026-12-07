import SignedJointDigits
import Mathlib.Algebra.Field.Subfield.Basic

open scoped ComplexConjugate
namespace Erdos132.JointValuationGrid
open SignedKrullLevel JointValuationDigits

variable {G : Type*} [LinearOrderedCommGroupWithZero G]
variable (v : Valuation ℂ G) (F : Subfield (Residue v))

/-- Inverse image of a chosen residue subfield, viewed in physical coordinates. -/
noncomputable def lift : Subring ℂ :=
  (F.toSubring.comap (red v)).map v.valuationSubring.toSubring.subtype

private theorem mem_lift (z : ℂ) :
    z∈lift v F ↔ ∃a:v.valuationSubring,red v a∈F ∧ (a:ℂ)=z := Iff.rfl

/-- The two divisibility conditions take place at conjugate valuations, and
the two prime-subfield conditions in the same actual residue field. -/
noncomputable def grid (e : ℂ) : AddSubgroup ℂ where
  carrier := {z | z/e∈lift v F ∧ conj (z/e)∈lift v F}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a+b)/e∈lift v F ∧ conj ((a+b)/e)∈lift v F
    rw [add_div,map_add]
    exact ⟨(lift v F).add_mem ha.1 hb.1,(lift v F).add_mem ha.2 hb.2⟩
  neg_mem' := by
    intro a ha
    change -a/e∈lift v F ∧ conj (-a/e)∈lift v F
    rw [neg_div,map_neg]
    exact ⟨(lift v F).neg_mem ha.1,(lift v F).neg_mem ha.2⟩

theorem seed (e : ℂ) (ne : e≠0) : e∈grid v F e := by
  change e/e∈lift v F ∧ conj (e/e)∈lift v F
  simp [ne]

private theorem normalized_iff (e z : ℂ) (ne : e≠0) :
    z/e∈lift v F ↔ ∃h : v z≤v e,displacement v e ne z h∈F := by
  rw [mem_lift]
  constructor
  · rintro ⟨a,ha,eq⟩
    have small := (v.mem_valuationSubring_iff (a:ℂ)).mp a.property
    rw [eq,v.map_div,div_le_one₀ (v.pos_iff.mpr ne)] at small
    have same : normalized v e ne z small=a := Subtype.ext eq.symm
    exact ⟨small,by simpa only [displacement,same] using ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨normalized v e ne z h,ha,rfl⟩

theorem mem_grid (e z : ℂ) (ne : e≠0) :
    z∈grid v F e ↔ ∃h : Fits v e z,
      (digits v e ne z h).1∈F ∧ (digits v e ne z h).2∈F := by
  have cen : conj e≠0 := fun eq => ne ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  change z/e∈lift v F ∧ conj (z/e)∈lift v F ↔ _
  rw [map_div₀,normalized_iff v F e z ne,normalized_iff v F (conj e) (conj z) cen]
  constructor
  · rintro ⟨⟨hx,x⟩,⟨hy,y⟩⟩
    exact ⟨⟨hx,hy⟩,x,y⟩
  · rintro ⟨h,x,y⟩
    exact ⟨⟨h.1,x⟩,⟨h.2,y⟩⟩

theorem all_occurrences (e u w : ℂ) (ne : e≠0) (nw : w≠0) (same : ‖u‖=‖w‖)
    (unit : v (u/w)=1) (prime : phase v (u/w) unit∈F) (old : w∈grid v F e) :
    u∈grid v F e := by
  obtain ⟨hw,x,y⟩ := (mem_grid v F e w ne).mp old
  obtain ⟨hu,eq⟩ := equal_displacements v e u w ne nw same unit hw
  apply (mem_grid v F e u ne).mpr
  refine ⟨hu,?_⟩
  rw [eq]
  exact ⟨F.mul_mem prime x,F.mul_mem (F.inv_mem prime) y⟩

noncomputable def region (e x : ℂ) : Set ℂ := {y | y-x∈grid v F e}

theorem region_eq (e x y : ℂ) : region v F e y=region v F e x ↔ y-x∈grid v F e := by
  constructor
  · intro eq
    have h : y∈region v F e y := by change y-y∈_; simp
    exact eq ▸ h
  · intro h
    ext z
    change z-y∈grid v F e ↔ z-x∈grid v F e
    constructor
    · intro hz
      rw [show z-x=(z-y)+(y-x) by ring]
      exact (grid v F e).add_mem hz h
    · intro hz
      rw [show z-y=(z-x)-(y-x) by ring]
      exact (grid v F e).sub_mem hz h

/-- A single occurrence of a nonzero physical distance within one grid
class puts every occurrence of that distance within a grid class. -/
theorem physical_locality (e a b x y : ℂ) (ne : e≠0) (sep : b≠a)
    (same : dist x y=dist a b) (unit : v ((y-x)/(b-a))=1)
    (prime : phase v ((y-x)/(b-a)) unit∈F) (old : region v F e b=region v F e a) :
    region v F e y=region v F e x := by
  apply (region_eq v F e x y).mpr
  apply all_occurrences v F e (y-x) (b-a) ne (sub_ne_zero.mpr sep) _ unit prime
    ((region_eq v F e a b).mp old)
  rw [←dist_eq_norm,←dist_eq_norm]
  exact (dist_comm y x).trans (same.trans (dist_comm a b))

end Erdos132.JointValuationGrid
#print axioms Erdos132.JointValuationGrid.seed
#print axioms Erdos132.JointValuationGrid.mem_grid
#print axioms Erdos132.JointValuationGrid.all_occurrences
#print axioms Erdos132.JointValuationGrid.physical_locality
