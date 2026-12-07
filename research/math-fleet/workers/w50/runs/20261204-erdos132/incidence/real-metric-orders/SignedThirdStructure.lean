import SignedRichParent

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedThirdStructure
open SignedValuationLevel SignedKrullLevel SignedColorCapacity SignedTripleCapacity SignedParentCounts
variable {K G D : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem related_grade (v : Valuation K G) {e : K} (ne : e≠0) {δ : Residue v} (nz : δ≠0)
    {x y : K} (active : related (parent v e) (digit v e ne) δ x y) :
    v (y-x)=v e := by
  have le := (parent_eq v e x y).mp active.1
  apply le_antisymm le
  apply le_of_not_gt
  intro low
  obtain ⟨_,eq⟩ := (same_child v e ne x y).mpr low
  have st := active.2
  rw [eq,sub_self] at st
  exact st.elim (fun h => nz h.symm) (fun h => nz (neg_eq_zero.mp h.symm))

/-- The two directions of this statement cover both global support of
every selected color and absence of any unselected interchild color in
each actual subparent. -/
theorem exact_edges (v : Valuation K G) (S : Finset K) (color : K→K→D) {e : K} (ne : e≠0)
    (δ : Residue v) (nz : δ≠0) (char : (3:Residue v)=0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a))
    {x y : K} (mx : x∈S) (my : y∈S) (diff : y≠x) :
    subparent (parent v e) (digit v e ne) δ x=subparent (parent v e) (digit v e ne) δ y ↔
      v (y-x)<v e ∨ color x y∈SignedBankLabels.labels v S color ne δ := by
  constructor
  · intro eq
    have par := congrArg Prod.fst eq
    change parent v e x=parent v e y at par
    by_cases digits : digit v e ne y=digit v e ne x
    · exact .inl ((same_child v e ne x y).mp ⟨par.symm,digits⟩)
    · have three : δ+δ+δ=0 := by linear_combination δ*char
      have cross := (subparent_edges (parent v e) (digit v e ne) δ three x y digits).mp eq
      exact .inr (SignedBankLabels.edge_mem v S color ne δ mx my diff.symm ⟨par.symm,cross.2⟩)
  · exact SignedBankLabels.physical_locality v S color ne δ nz char signed mx my diff

theorem exclusive (v : Valuation K G) (S : Finset K) (color : K→K→D) {e : K} (ne : e≠0)
    (δ : Residue v) (nz : δ≠0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a))
    {x y : K} (mx : x∈S) (my : y∈S) (diff : y≠x) (lower : v (y-x)<v e) :
    color x y∉SignedBankLabels.labels v S color ne δ := by
  intro h
  have val := related_grade v ne nz (SignedBankLabels.support v S color ne δ nz signed mx my diff h)
  exact (ne_of_lt lower) val

/-- A selected subparent has at most three whole children. This bound is
valid even when the residue field, set of parents, or site field is infinite. -/
theorem size {I P k : Type*} [AddCommGroup k] (S : Finset I) (parent : I→P)
    (digit : I→k) (δ : k) (B : ℕ) (small : ∀p a,(child S parent digit p a).card≤B)
    {p : P×Finset k} (seen : p∈S.image (subparent parent digit δ)) :
    (cell S (subparent parent digit δ) p).card≤3*B := by
  classical
  obtain ⟨u,_,eq⟩ := mem_image.mp seen
  let T := cell S (subparent parent digit δ) p
  have digits : (T.image digit).card≤3 := by
    change ((S.filter (fun x => subparent parent digit δ x=p)).image digit).card≤3
    rw [←eq]
    exact subparent_digits S parent digit δ u
  have fiber (a : k) (_ : a∈T.image digit) : (T.filter (fun x => digit x=a)).card≤B := by
    apply le_trans (card_le_card (t:=child S parent digit p.1 a) ?_) (small _ _)
    intro x hx
    obtain ⟨inT,c⟩ := mem_filter.mp hx
    obtain ⟨inS,groupEq⟩ := mem_filter.mp inT
    have coord := congrArg Prod.fst groupEq
    exact mem_filter.mpr ⟨inS,coord,c⟩
  have found (x : I) (hx : x∈T) : digit x∈T.image digit := mem_image_of_mem digit hx
  have sum := card_eq_sum_card_fiberwise (f:=digit) found
  change T.card≤3*B
  calc
    _ = _ := sum
    _ ≤ ∑_a∈T.image digit,B := sum_le_sum fiber
    _ = (T.image digit).card*B := by simp
    _ ≤ 3*B := Nat.mul_le_mul_right B digits

/-- Three child sizes x,y,z give at most this many unordered cross pairs.
The identity supplies the exact rich-parent population thresholds 7 and 10. -/
theorem three_parts (x y z : ℕ) :
    3*(x*y+x*z+y*z)≤(x+y+z)^2 := by
  zify
  nlinarith only [sq_nonneg ((x:ℤ)-(y:ℤ)),sq_nonneg ((x:ℤ)-(z:ℤ)),sq_nonneg ((y:ℤ)-(z:ℤ))]

theorem rich_size (x y z k : ℕ) (rich : k*(x+y+z)<x*y+x*z+y*z) : 3*k<x+y+z := by
  have b := three_parts x y z
  by_contra! small
  have h := Nat.mul_le_mul_right (x+y+z) small
  nlinarith only [b,h,rich]

end Erdos132.SignedThirdStructure
#print axioms Erdos132.SignedThirdStructure.exact_edges
#print axioms Erdos132.SignedThirdStructure.exclusive
#print axioms Erdos132.SignedThirdStructure.size
#print axioms Erdos132.SignedThirdStructure.rich_size
