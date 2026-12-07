module
prelude
public import CubicImageLedger

@[expose] public section
namespace Erdos41.CubicImageRankBound
open CubicImageLedger

private theorem separated (x : Nat → Int) (m i k : Nat)
    (increasing : ∀r,r+1<m → x r<x (r+1)) (good : i+k<m) :
    (k:Int)≤x (i+k)-x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := ih (show i+k<m by omega)
    have h := increasing (i+k) (by omega)
    rw [show i+(k+1)=i+k+1 by omega]
    omega

/-- The leading coefficient of any integer cubic meeting a physical
interval at m distinct input sites is bounded by 43R/m³, uniformly in
the physical position, input positions, and the three other coefficients. -/
theorem leading_times_count_cube (a b c d L R : Int) (x : Nat → Int) (m : Nat)
    (large : 12≤m) (increasing : ∀r,r+1<m → x r<x (r+1))
    (window : ∀i,i<m → L≤value a b c d (x i) ∧ value a b c d (x i)≤L+R) :
    -(43*R)≤a*(m:Int)^3 ∧ a*(m:Int)^3≤43*R := by
  let h := (m-1)/3
  have hp : 0<h := by dsimp [h]; omega
  have hm : 3*h<m := by dsimp [h]; omega
  have small : m≤4*h := by dsimp [h]; omega
  let u := x h-x 0
  let v := x (2*h)-x h
  let w := x (3*h)-x (2*h)
  have hu : (h:Int)≤u := by simpa only [u,Nat.zero_add] using separated x m 0 h increasing (by omega)
  have hv : (h:Int)≤v := by simpa only [v,show h+h=2*h by omega] using separated x m h h increasing (by omega)
  have hw : (h:Int)≤w := by simpa only [w,show 2*h+h=3*h by omega] using separated x m (2*h) h increasing (by omega)
  have z1 : x 0+u=x h := by dsimp [u]; omega
  have z2 : x 0+u+v=x (2*h) := by dsimp [u,v]; omega
  have z3 : x 0+u+v+w=x (3*h) := by dsimp [u,v,w]; omega
  have raw := leading_coefficient a b c d (x 0) (h:Int) u v w R L (by omega) hu hv hw
    (window 0 (by omega)) (by rw [z1]; exact window _ (by omega))
    (by rw [z2]; exact window _ (by omega)) (by rw [z3]; exact window _ hm)
  have nn : 0≤R := by have := window 0 (by omega); omega
  have ih : (m:Int)≤4*(h:Int) := by omega
  have nc : 0≤(m:Int)^3 := Int.pow_nonneg (by omega)
  have cube : (m:Int)^3≤64*(h:Int)^3 := by
    have first := Int.mul_le_mul ih ih (by omega) (by omega)
    have second := Int.mul_le_mul first ih (by omega) (Int.mul_nonneg (by omega) (by omega))
    have id : (4*(h:Int))*(4*h)*(4*h)=64*h^3 := by grind
    rw [←id]; simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using second
  have endpoint (k:Int) (up : 3*(h:Int)^3*k≤2*R) : k*(m:Int)^3≤43*R := by
    cases Int.le_total 0 k with
    | inr neg => exact Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg neg nc) (by omega)
    | inl pos =>
      have m1 := Int.mul_le_mul_of_nonneg_left cube pos
      have ident : 3*(k*(64*(h:Int)^3))=64*(3*(h:Int)^3*k) := by grind
      omega
  have neg : 3*(h:Int)^3*(-a)=-(3*(h:Int)^3*a) := by grind
  have lower := endpoint (-a) (by rw [neg]; omega)
  rw [Int.neg_mul] at lower
  exact ⟨by omega,endpoint a raw.2⟩

end Erdos41.CubicImageRankBound
#print axioms Erdos41.CubicImageRankBound.leading_times_count_cube
