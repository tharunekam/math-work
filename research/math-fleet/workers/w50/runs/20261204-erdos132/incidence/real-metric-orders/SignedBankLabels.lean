import SignedActualGrades
import SignedParentCounts
import SignedTripleCapacity

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedBankLabels
open SignedValuationLevel SignedKrullLevel SignedColorCapacity SignedTripleCapacity
variable {K G D : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

/-- Every observed physical label on the *chosen* signed difference,
including all parents, with duplicates erased. -/
noncomputable def labels (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {e : K} (ne : e≠0) (δ : Residue v) : Finset D :=
  (edges S (parent v e) (digit v e ne) δ).image (fun p => color p.1 p.2)

theorem edge_mem (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {e : K} (ne : e≠0) (δ : Residue v) {x y : K} (hx : x∈S) (hy : y∈S) (diff : x≠y)
    (hit : related (parent v e) (digit v e ne) δ x y) :
    color x y∈labels v S color ne δ :=
  mem_image.mpr ⟨(x,y),(mem_edges _ _ _ _ _ _).mpr ⟨⟨hx,hy,diff⟩,hit⟩,rfl⟩

/-- A physical label cannot occur both inside and outside a selected bank.
This proves the global support premise needed in the counting theorems
directly from the actual valuation and equal-length ratios. -/
theorem support (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {e : K} (ne : e≠0) (δ : Residue v) (nz : δ≠0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a))
    {x y : K} (mx : x∈S) (my : y∈S) (diff : y≠x)
    (inBank : color x y∈labels v S color ne δ) :
    related (parent v e) (digit v e ne) δ x y := by
  obtain ⟨⟨a,b⟩,w,eq⟩ := mem_image.mp inBank
  obtain ⟨⟨ma,mb,ab⟩,couple⟩ := (mem_edges _ _ _ _ _ _).mp w
  have bound := (parent_eq v e a b).mp couple.1
  have old := couple.2
  rw [digits_sub v e ne a b bound] at old
  have notzero : displacement v e ne (b-a) bound≠0 := by
    rcases old with h|h
    · exact h.trans_ne nz
    · exact h.trans_ne (neg_ne_zero.mpr nz)
  have grade : v (b-a)=v e := by
    apply le_antisymm bound
    apply le_of_not_gt
    intro small
    exact notzero ((displacement_zero v e ne _ bound).mpr small)
  have same := signed a ma b mb ab.symm x mx y my diff eq.symm
  obtain ⟨par,step⟩ := actual_signed_bank v ne grade x y same
  refine ⟨par,?_⟩
  rcases step with p|m <;> rcases old with pos|neg
  · exact .inl (p.trans pos)
  · exact .inr (p.trans neg)
  · exact .inr (m.trans (congrArg Neg.neg pos))
  · exact .inl (by simpa only [neg_neg] using m.trans (congrArg Neg.neg neg))

theorem count (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {e : K} (ne : e≠0) (δ : Residue v) (nz : δ≠0) (b : ℕ)
    (cap : ∀p a,(child S (parent v e) (digit v e ne) p a).card≤b)
    (signed : ∀a∈S,∀c∈S,c≠a→∀x∈S,∀y∈S,y≠x→color x y=color a c→SignedRatio v (y-x) (c-a))
    (observed : (labels v S color ne δ).Nonempty)
    (abundant : ∀d∈labels v S color ne δ,S.card<pairCount S color d) :
    (labels v S color ne δ).card<b := by
  apply abundant_colors_lt S _ observed color (parent v e) (digit v e ne) δ b cap _ abundant
  exact fun _ mx _ my diff h => support v S color ne δ nz signed mx my diff h

/-- Every lower-grade edge stays wholly within one subparent for *every*
choice of δ. In particular this holds simultaneously for diameter and the
short second-grade length. -/
theorem lower_stays (v : Valuation K G) {e : K} (ne : e≠0) (δ : Residue v)
    {x y : K} (low : v (y-x)<v e) :
    subparent (parent v e) (digit v e ne) δ x=subparent (parent v e) (digit v e ne) δ y := by
  obtain ⟨p,d⟩ := (same_child v e ne x y).mpr low
  simp only [subparent,p,d]

theorem physical_locality (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {e : K} (ne : e≠0) (δ : Residue v) (nz : δ≠0) (char : (3:Residue v)=0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a))
    {x y : K} (mx : x∈S) (my : y∈S) (diff : y≠x) :
    (v (y-x)<v e ∨ color x y∈labels v S color ne δ) →
      subparent (parent v e) (digit v e ne) δ x=subparent (parent v e) (digit v e ne) δ y := by
  rintro (low|inBank)
  · exact lower_stays v ne δ low
  · obtain ⟨par,step⟩ := support v S color ne δ nz signed mx my diff inBank
    have three : δ+δ+δ=0 := by linear_combination δ*char
    have distinct : digit v e ne y≠digit v e ne x := by
      intro h
      rw [h,sub_self] at step
      exact step.elim (fun q => nz q.symm) (fun q => nz (neg_eq_zero.mp q.symm))
    exact (subparent_edges _ _ δ three x y distinct).mpr ⟨par.symm,step⟩

end Erdos132.SignedBankLabels
#print axioms Erdos132.SignedBankLabels.support
#print axioms Erdos132.SignedBankLabels.count
#print axioms Erdos132.SignedBankLabels.physical_locality
