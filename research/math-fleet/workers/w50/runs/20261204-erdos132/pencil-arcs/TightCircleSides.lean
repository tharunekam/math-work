import DiskBoundaryOrder

namespace Erdos132.TightCircleSides
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec dot sq)

def cross (u v : Vec) : ℝ := u.1*v.2-u.2*v.1

/-- A point of the same circle lying strictly inside or on the tight cap
other than its chosen endpoint lies strictly on the side of the endpoint's
diameter selected by the normal. This also excludes antipodal ties. -/
theorem cap_strict_side (q y z : Vec) {t : ℝ} (tpos : 0<t)
    (tight : dot q y=t) (inside : t≤dot q z) (radius : sq y=sq z) (ne : y≠z) :
    0<cross y q*cross y z := by
  have separation : 0<(y.1-z.1)^2+(y.2-z.2)^2 := by
    by_cases eq : y.1=z.1
    · have other : y.2≠z.2 := fun h=>ne (Prod.ext eq h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr other))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr eq)) (sq_nonneg _)
  have strict : dot y z<sq y := by
    dsimp [sq,dot] at radius ⊢
    nlinarith only [radius,separation]
  have ynonneg : 0≤sq y := by
    dsimp [sq,dot]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have compare := mul_le_mul_of_nonneg_left inside ynonneg
  have gap := mul_pos tpos (sub_pos.mpr strict)
  have identity : cross y q*cross y z=sq y*dot q z-dot q y*dot y z := by
    dsimp [cross,sq,dot]
    ring
  rw [identity,tight]
  nlinarith only [compare,gap]

/-- At a site tight for a cap excluding at most t points, at least
m-t-1 points strictly survive on one fixed side of its diameter. -/
theorem many_on_one_side (X : Finset Vec) {y q : Vec} {t : ℝ} (budget : ℕ)
    (tpos : 0<t) (tight : dot q y=t) (radius : ∀z∈X,sq y=sq z)
    (outside : (X.filter (fun z=>dot q z<t)).card≤budget) :
    X.card≤budget+1+(X.filter (fun z=>0<cross y q*cross y z)).card := by
  classical
  let good := X.filter (fun z=>0<cross y q*cross y z)
  let bad := X.filter (fun z=>dot q z<t)
  have cover : X⊆insert y (bad∪good) := by
    intro z hz
    by_cases first : z=y
    · simpa only [first] using mem_insert_self y (bad∪good)
    by_cases low : dot q z<t
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hz,low⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
        ⟨hz,cap_strict_side q y z tpos tight (le_of_not_gt low) (radius z hz) first.symm⟩))
  have one := (card_le_card cover).trans (card_insert_le _ _)
  have two := card_union_le bad good
  change bad.card≤budget at outside
  change X.card≤budget+1+good.card
  omega

end Erdos132.TightCircleSides
#print axioms Erdos132.TightCircleSides.cap_strict_side
#print axioms Erdos132.TightCircleSides.many_on_one_side
