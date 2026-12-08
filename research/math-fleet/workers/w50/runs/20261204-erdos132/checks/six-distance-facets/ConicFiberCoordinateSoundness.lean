import ConicFiberCoordinateCore
import PhysicalObserverIntervalSoundness
import RealRootCoverPolynomial

namespace Erdos132.ConicFiber
open Erdos132.RoundedInterval (Rep whole_rep zero_rep add_rep mul_rep nearCenter_rep)
open Erdos132.ObserverInterval (times_rep divided_rep)
open Erdos132.RealRootCover (Coeffs val)
open Erdos132.ConicFrame (Diagram xrow yrow)

theorem integer_rep (D n : Int) : Rep D (integer D n) (n:ℝ) := by
  apply whole_rep
  push_cast
  exact ⟨le_rfl,le_rfl⟩

theorem horner_rep (D : Int) (hd : 0<D) (b : RoundedInterval.Box) (x : ℝ)
    (bx : Rep D b x) (p : Coeffs) (h : hornerOK D b p=true) : Rep D (horner D b p) (val x p) := by
  induction p with
  | nil => exact zero_rep D
  | cons a p ih =>
    obtain ⟨product,more⟩:=Bool.and_eq_true_iff.mp h
    exact add_rep (integer_rep D a) (mul_rep hd bx (ih more) product)

theorem sqrt_box_rep (D : Int) (pos : 0<D) (ok : sqrtOK D=true) :
    Rep D sqrtBox (Real.sqrt 3) := by
  have h : 0≤sqrtLo ∧ 0≤sqrtLo+1 ∧ sqrtLo^2≤3*D^2 ∧ 3*D^2≤(sqrtLo+1)^2 := of_decide_eq_true ok
  have l : (0:ℝ)≤sqrtLo := by exact_mod_cast h.1
  have u : (0:ℝ)≤(sqrtLo+1:Int) := by exact_mod_cast h.2.1
  have d : (0:ℝ)<D := by exact_mod_cast pos
  have x := mul_nonneg d.le (Real.sqrt_nonneg 3)
  have square : ((D:ℝ)*Real.sqrt 3)^2=3*D^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  apply whole_rep
  constructor
  · apply (sq_le_sq₀ l x).mp
    rw [square]
    exact_mod_cast h.2.2.1
  · apply (sq_le_sq₀ x u).mp
    rw [square]
    exact_mod_cast h.2.2.2

/-- The actual point in the equilateral frame belongs to the original
757-box observer bank for this exceptional parameter. -/
theorem pin_enclosed (C : Diagram) (E : Fiber) (cert : valid C E=true)
    (t : ℝ) (bay : (E.lo:ℝ)≤E.D*t ∧ E.D*t≤(E.hi:ℝ)) (i : Nat) (hi : i<7) :
    let q := val t C.common
    let a := val t (xrow C i)
    let b := val t (yrow C i)
    let x := (2*a+b)/(6*q)
    let y := (Real.sqrt 3*b)/(6*q)
    let c := center E i
    ((c.1:ℝ)-3≤10000000000*x ∧ 10000000000*x≤(c.1:ℝ)+3) ∧
      ((c.2:ℝ)-3≤10000000000*y ∧ 10000000000*y≤(c.2:ℝ)+3) := by
  obtain ⟨top,all⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨first,commonOK⟩:=Bool.and_eq_true_iff.mp top
  obtain ⟨info,rootOK⟩:=Bool.and_eq_true_iff.mp first
  have data : 0<E.D ∧ E.lo≤E.hi ∧ E.centers.length=7 := of_decide_eq_true info
  have tRep : Rep E.D (interval E) t:=whole_rep bay
  have q:=horner_rep E.D data.1 _ t tRep C.common commonOK
  have eq:=List.all_eq_true.mp all i (List.mem_range.mpr hi)
  obtain ⟨both,bounds⟩:=Bool.and_eq_true_iff.mp eq
  obtain ⟨poly,arith⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨xa,ya⟩:=Bool.and_eq_true_iff.mp poly
  obtain ⟨mxd,yd⟩:=Bool.and_eq_true_iff.mp arith
  obtain ⟨prod,xd⟩:=Bool.and_eq_true_iff.mp mxd
  obtain ⟨xc,yc⟩:=Bool.and_eq_true_iff.mp bounds
  have a:=horner_rep E.D data.1 _ t tRep _ xa
  have b:=horner_rep E.D data.1 _ t tRep _ ya
  have sqrtR:=sqrt_box_rep E.D data.1 rootOK
  have px:=divided_rep data.1 (add_rep (times_rep 2 a) b) (times_rep 6 q) xd
  have py:=divided_rep data.1 (mul_rep data.1 sqrtR b prod) (times_rep 6 q) yd
  exact ⟨nearCenter_rep data.1 (by decide) px xc,nearCenter_rep data.1 (by decide) py yc⟩

end Erdos132.ConicFiber
#print axioms Erdos132.ConicFiber.horner_rep
#print axioms Erdos132.ConicFiber.pin_enclosed

