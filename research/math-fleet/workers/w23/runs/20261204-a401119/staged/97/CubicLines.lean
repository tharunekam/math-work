import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AgreementSieve
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

def cubicPowerMap (S T : K →+* K) (x : K) : K := x * S x * T x

def cubicDerivative (S T : K →+* K) (x : K) : K :=
  cubicPowerMap S T (x+1) + cubicPowerMap S T x

def cubicLinear (S T : K →+* K) (x : K) : K := x + S x + T x

def cubicQuadratic (S T : K →+* K) (x : K) : K :=
  x * S x + x * T x + S x * T x

theorem cubic_derivative_expand (S T : K →+* K) (x : K) :
    cubicDerivative S T x = 1 + cubicLinear S T x + cubicQuadratic S T x := by
  simp only [cubicDerivative,cubicPowerMap,cubicLinear,cubicQuadratic,map_add,map_one]
  linear_combination (x * S x * T x) * CharTwo.add_self_eq_zero (1:K)

theorem cubic_affine_line (S T : K →+* K) (x u c : K) (hs : S c=c) (ht : T c=c) :
    cubicDerivative S T (x+c*u) = cubicDerivative S T x +
      c*(cubicLinear S T u+cubicLinear S T x*cubicLinear S T u+cubicLinear S T (x*u)) +
      c^2*cubicQuadratic S T u := by
  simp only [cubic_derivative_expand,cubicLinear,cubicQuadratic,map_add,map_mul,hs,ht]
  linear_combination -(c*(x*u+S x*S u+T x*T u)) * CharTwo.add_self_eq_zero (1:K)

omit [CharP K 2] in
theorem cubic_quadratic_inverse (S T : K →+* K) {u : K} (hu : u≠0) :
    cubicQuadratic S T u = cubicPowerMap S T u * cubicLinear S T (u⁻¹) := by
  have hs : S u ≠ 0 := (map_ne_zero S).mpr hu
  have ht : T u ≠ 0 := (map_ne_zero T).mpr hu
  simp only [cubicQuadratic,cubicPowerMap,cubicLinear,map_inv₀]
  field_simp [hu,hs,ht]; ring

theorem cubic_line_of_collision (S T : K →+* K) (x u c : K) (hs : S c=c) (ht : T c=c)
    (h : cubicDerivative S T (x+u)=cubicDerivative S T x) :
    cubicDerivative S T (x+c*u)=cubicDerivative S T x+(c^2+c)*cubicQuadratic S T u := by
  have he := cubic_affine_line S T x u 1 (map_one S) (map_one T)
  simp only [one_mul,one_pow,h] at he
  have hz : (cubicLinear S T u+cubicLinear S T x*cubicLinear S T u+cubicLinear S T (x*u))+
      cubicQuadratic S T u=0 := by linear_combination -he
  have hm := CharTwo.add_eq_zero.mp hz
  rw [cubic_affine_line S T x u c hs ht,hm]
  ring

theorem cubic_derivative_base_shift (S T : K →+* K) (x c : K) (hs : S c=c) (ht : T c=c) :
    cubicDerivative S T (x+c) = cubicDerivative S T x+(c^2+c) := by
  simp only [cubic_derivative_expand,cubicLinear,cubicQuadratic,map_add,hs,ht]
  linear_combination (c*(1+x+S x+T x+c)) * CharTwo.add_self_eq_zero (1:K)

theorem cubic_plane_of_collision (S T : K →+* K) (x u c e : K)
    (hc : S c=c) (hc' : T c=c) (he : S e=e) (he' : T e=e)
    (h : cubicDerivative S T (x+u)=cubicDerivative S T x) :
    cubicDerivative S T ((x+c*u)+e) = cubicDerivative S T x +
      (c^2+c)*cubicQuadratic S T u+(e^2+e) := by
  rw [cubic_derivative_base_shift S T _ _ he he',cubic_line_of_collision S T _ _ _ hc hc' h]

theorem cubic_frobenius_power (a b : ℕ) (x : K) :
    cubicPowerMap (iterateFrobenius K 2 a) (iterateFrobenius K 2 b) x =
      x^(1+2^a+2^b) := by
  simp only [cubicPowerMap,iterateFrobenius_def,pow_add,pow_one]

theorem cubic_linear_fixed (S T : K →+* K) {c : K} (hs : S c=c) (ht : T c=c) :
    cubicLinear S T c=c := by
  simp only [cubicLinear,hs,ht,CharTwo.add_self_eq_zero,zero_add]

omit [CharP K 2] in
theorem cubic_linear_fixed_smul (S T : K →+* K) {c : K} (hs : S c=c) (ht : T c=c)
    (y : K) : cubicLinear S T (c*y) = c * cubicLinear S T y := by
  simp only [cubicLinear,map_mul,hs,ht,mul_add]

theorem cubic_const_line_inverse_kernel (S T : K →+* K) {u v : K}
    (hu : u≠0) (hi : cubicLinear S T (u⁻¹)=0) (hl : cubicLinear S T u=v)
    (hvs : S v=v) (hvt : T v=v) (c : K) (hs : S c=c) (ht : T c=c) :
    cubicDerivative S T (v*u⁻¹+c*u) = cubicDerivative S T (v*u⁻¹) := by
  have hq : cubicQuadratic S T u=0 := by rw [cubic_quadratic_inverse S T hu,hi,mul_zero]
  have hx : cubicLinear S T (v*u⁻¹)=0 := by
    rw [cubic_linear_fixed_smul S T hvs hvt,hi,mul_zero]
  have hxu : v*u⁻¹*u=v := by rw [mul_assoc,inv_mul_cancel₀ hu,mul_one]
  rw [cubic_affine_line S T _ _ _ hs ht,hx,zero_mul,add_zero,hxu,
    cubic_linear_fixed S T hvs hvt,hl,CharTwo.add_self_eq_zero,hq,mul_zero,mul_zero,add_zero,add_zero]

theorem cubic_line_fiber_lower {E : Type*} [Field E] [Finite K]
    (ι : E →+* K) (S T : K →+* K) {u v : K} (hu : u≠0)
    (hi : cubicLinear S T (u⁻¹)=0) (hl : cubicLinear S T u=v)
    (hvs : S v=v) (hvt : T v=v) (hs : ∀ c, S (ι c)=ι c) (ht : ∀ c, T (ι c)=ι c) :
    Nat.card E ≤ Set.ncard {x : K | cubicDerivative S T x=cubicDerivative S T (v*u⁻¹)} := by
  rw [← Set.ncard_univ]
  apply Set.ncard_le_ncard_of_injOn (fun c : E => v*u⁻¹+ι c*u)
  · intro c _
    exact cubic_const_line_inverse_kernel S T hu hi hl hvs hvt _ (hs c) (ht c)
  · intro a _ b _ h
    exact ι.injective (mul_right_cancel₀ hu (add_left_cancel h))

theorem cubic_diffUnif_of_inverse_kernel {E : Type*} [Field E] (n a b : ℕ)
    (ι : E →+* GaloisField 2 n) (u v : GaloisField 2 n) (hu : u≠0)
    (hi : cubicLinear (iterateFrobenius _ 2 a) (iterateFrobenius _ 2 b) (u⁻¹)=0)
    (hl : cubicLinear (iterateFrobenius _ 2 a) (iterateFrobenius _ 2 b) u=v)
    (hvs : iterateFrobenius _ 2 a v=v) (hvt : iterateFrobenius _ 2 b v=v)
    (hs : ∀ c, iterateFrobenius _ 2 a (ι c)=ι c)
    (ht : ∀ c, iterateFrobenius _ 2 b (ι c)=ι c) :
    Nat.card E ≤ OMA.S_oeis_a401119.diffUnif n (1+2^a+2^b) := by
  let S := iterateFrobenius (GaloisField 2 n) 2 a
  let T := iterateFrobenius (GaloisField 2 n) 2 b
  have h := cubic_line_fiber_lower ι S T hu hi hl hvs hvt hs ht
  apply h.trans
  have hpow (x : GaloisField 2 n) :
      cubicDerivative S T x=(x+1)^(1+2^a+2^b)+x^(1+2^a+2^b) := by
    simp only [cubicDerivative,S,T,cubic_frobenius_power]
  simpa only [hpow,differenceFiber] using
    ncard_differenceFiber_le_diffUnif n (1+2^a+2^b) 1 (cubicDerivative S T (v*u⁻¹)) one_ne_zero

end MathFleet.W23.A401119
