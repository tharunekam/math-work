import ConicObserverPolynomials
import ConicObserverEquations
import RealRootCoverPolynomial

namespace Erdos132.ConicSpokes
open Erdos132.RealRootCover (Coeffs val val_add val_scale val_mul val_agree agree)
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram xrow yrow edge)

noncomputable def evalP (t z : ℝ) (L : Pencil) : ℝ := val t L.base+val t L.delta*z

theorem val_sub (t : ℝ) (p q : Coeffs) : val t (RealRootCover.sub p q)=val t p-val t q := by
  rw [RealRootCover.sub,val_add,val_scale]
  norm_num
  <;> ring

theorem val_qp (t : ℝ) (p q : Coeffs) : val t (qp p q)=normForm (val t p) (val t q) := by
  unfold qp normForm
  rw [val_add,val_add,val_mul,val_mul,val_mul]
  ring

theorem eval_x (C : Diagram) (i j k : Nat) (t z : ℝ) :
    evalP t z (anchor C i j k).xp=val t C.common+evalP t z (spokeRadius C i)-
      2*evalP t z (spokeRadius C j)+evalP t z (spokeRadius C k) := by
  simp only [evalP,anchor,xNumerator,val_add,val_sub,val_scale,val]
  push_cast
  ring

theorem eval_y (C : Diagram) (i j k : Nat) (t z : ℝ) :
    evalP t z (anchor C i j k).yp=val t C.common+evalP t z (spokeRadius C i)+
      evalP t z (spokeRadius C j)-2*evalP t z (spokeRadius C k) := by
  simp only [evalP,anchor,yNumerator,val_add,val_sub,val_scale,val]
  push_cast
  ring

theorem eval_circle (C : Diagram) (i j k : Nat) (t z : ℝ)
    (circle : normForm (evalP t z (anchor C i j k).xp) (evalP t z (anchor C i j k).yp)=
      9*val t C.common*evalP t z (anchor C i j k).ra) :
    val t (anchor C i j k).c₀+val t (anchor C i j k).c₁*z+val t (anchor C i j k).c₂*z^2=0 := by
  have eq:=quadratic_spoke (val t (anchor C i j k).xp.base) (val t (anchor C i j k).xp.delta)
      (val t (anchor C i j k).yp.base) (val t (anchor C i j k).yp.delta)
      (val t (spokeRadius C i).base) (val t (spokeRadius C i).delta) (val t C.common) z circle
  simp only [anchor,val_sub,val_add,val_scale,val_mul,val_qp,Int.cast_ofNat] at eq ⊢
  linear_combination eq

theorem eval_line (F : Family) (C : Diagram) (A : Anchor) (n label : Nat) (t z : ℝ)
    (h : 9*val t C.common*(val t (edge F C (originalSite F 0) n)+evalP t z A.ra-
      evalP t z (spokeRadius C label))-evalP t z A.xp*(2*val t (xrow C n)+val t (yrow C n))-
      evalP t z A.yp*(val t (xrow C n)+2*val t (yrow C n))=0) :
    evalP t z (line F C A n label)=0 := by
  simp only [evalP,line,val_sub,val_mul,val_add,val_scale,Int.cast_ofNat]
  unfold evalP at h
  linear_combination h

theorem mixed_vanishes (A : Anchor) (L : Pencil) (t z : ℝ)
    (circle : val t A.c₀+val t A.c₁*z+val t A.c₂*z^2=0) (spoke : evalP t z L=0) :
    val t (mixed A L)=0 := by
  simp only [mixed,val_add,val_sub,val_mul]
  have h:=quadratic_linear _ _ _ _ _ z circle spoke
  linear_combination h

theorem pair_vanishes (L R : Pencil) (t z : ℝ) (a : evalP t z L=0) (b : evalP t z R=0) :
    val t (pair L R)=0 := by
  simp only [pair,val_sub,val_mul]
  exact two_lines _ _ _ _ z a b

end Erdos132.ConicSpokes
#print axioms Erdos132.ConicSpokes.eval_x
#print axioms Erdos132.ConicSpokes.eval_y
#print axioms Erdos132.ConicSpokes.eval_circle
#print axioms Erdos132.ConicSpokes.eval_line
#print axioms Erdos132.ConicSpokes.mixed_vanishes
#print axioms Erdos132.ConicSpokes.pair_vanishes
