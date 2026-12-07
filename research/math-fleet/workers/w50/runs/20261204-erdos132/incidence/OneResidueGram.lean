import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.OneResidueGram

/-- The determinant of the symmetric matrix with rows (a,b,c),(b,d,e),(c,e,f). -/
def symdet {K : Type*} [CommRing K] (a b c d e f : K) : K :=
  a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2

/-- The doubled anchored Gram determinant written directly in the six squares.
It avoids all division, including at the residue step. -/
def anchored {K : Type*} [CommRing K] (ab ac ad bc bd cd : K) : K :=
  symdet (2*ab) (ab+ac-bc) (ab+ad-bd) (2*ac) (ac+ad-cd) (2*ad)

theorem planar (ax ay bx by_ cx cy : ℝ) :
    anchored (ax^2+ay^2) (bx^2+by_^2) (cx^2+cy^2)
      ((ax-bx)^2+(ay-by_)^2) ((ax-cx)^2+(ay-cy)^2)
      ((bx-cx)^2+(by_-cy)^2)=0 := by
  unfold anchored symdet
  ring

/-- Thus a normalized planar four-clique cannot have all six squares reducing
to one in any nonzero target of characteristic three. -/
theorem obstruction {K S : Type*} [CommRing K] [CommRing S] [Nontrivial S]
    (map : K →+* S) (three : (3:S)=0) {ab ac ad bc bd cd : K}
    (sab : map ab=1) (sac : map ac=1) (sad : map ad=1)
    (sbc : map bc=1) (sbd : map bd=1) (scd : map cd=1) :
    anchored ab ac ad bc bd cd ≠ 0 := by
  intro h
  have reduced := congrArg map h
  simp only [anchored,symdet,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,
    sab,sac,sad,sbc,sbd,scd] at reduced
  have four : (4:S)=0 := by
    calc
      (4:S) = (2*1)*(2*1)*(2*1)+2*(1+1-1)*(1+1-1)*(1+1-1)-
          (2*1)*(1+1-1)^2-(2*1)*(1+1-1)^2-(2*1)*(1+1-1)^2 := by ring
      _ = 0 := reduced
  apply (one_ne_zero : (1:S)≠0)
  calc
    (1:S) = 4-3 := by ring
    _ = 0 := by rw [four,three]; ring

end Erdos132.OneResidueGram
#print axioms Erdos132.OneResidueGram.planar
#print axioms Erdos132.OneResidueGram.obstruction
