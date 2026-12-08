import ConicPolynomialReduction
import RealRootCoverPolynomial

namespace Erdos132.ConicReduction
open Erdos132.RealRootCover (Coeffs val val_agree val_mul val_add val_scale)

private theorem prod_ne (x : ℝ) (ps : List Coeffs) (h : ∀ p∈ps,val x p≠0) :
    val x (prod ps)≠0 := by
  induction ps with
  | nil => simp [prod,val]
  | cons p ps ih =>
    rw [prod,val_mul]
    exact mul_ne_zero (h p (.head _)) (ih (fun q m=>h q (.tail _ m)))

theorem reduction_sound (x : ℝ) (bad : List Coeffs) (R : Reduction)
    (ep : ∀ j,j<bad.length → val x (bad.getD j [])≠0)
    (cert : valid bad R=true) (root : val x R.raw=0) : val x R.out=0 := by
  obtain ⟨a,ret⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨a,rem⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨scalar,factors⟩:=Bool.and_eq_true_iff.mp a
  have nz : R.scalar≠0:=of_decide_eq_true scalar
  have nzR : (R.scalar:ℝ)≠0:=by exact_mod_cast nz
  by_contra notRoot
  have remNZ (r : Removed) (member : r∈R.removed) : val x r.factor≠0 := by
    obtain ⟨inRange,identity⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rem r member)
    have a:=val_agree x _ _ identity
    rw [val_mul] at a
    intro zero
    rw [zero,zero_mul] at a
    exact ep _ (of_decide_eq_true inRange) a
  have retNZ (r : Retained) (member : r∈R.retained) : val x r.factor≠0 := by
    have a:=val_agree x _ _ (List.all_eq_true.mp ret r member)
    rw [val_mul] at a
    intro zero
    rw [zero,zero_mul] at a
    exact notRoot a
  have p:=val_agree x _ _ factors
  rw [val_scale,val_mul,root] at p
  have rm:=prod_ne x (R.removed.map Removed.factor) (fun r m=>by
    obtain ⟨k,h,e⟩:=List.mem_map.mp m
    exact e ▸ remNZ k h)
  have rt:=prod_ne x (R.retained.map Retained.factor) (fun r m=>by
    obtain ⟨k,h,e⟩:=List.mem_map.mp m
    exact e ▸ retNZ k h)
  exact (mul_ne_zero nzR (mul_ne_zero rm rt)) p.symm

theorem bezout_sound (x : ℝ) (B : Bezout) (cert : validBezout B=true)
    (l : val x B.left=0) (r : val x B.right=0) : val x B.out=0 := by
  obtain ⟨nonzero,eq⟩:=Bool.and_eq_true_iff.mp cert
  have nz : B.scalar≠0:=of_decide_eq_true nonzero
  have p:=val_agree x _ _ eq
  rw [val_add,val_mul,val_mul,val_scale,l,r,mul_zero,mul_zero,add_zero] at p
  exact (mul_eq_zero.mp p.symm).resolve_left (by exact_mod_cast nz)

end Erdos132.ConicReduction
#print axioms Erdos132.ConicReduction.reduction_sound
#print axioms Erdos132.ConicReduction.bezout_sound
