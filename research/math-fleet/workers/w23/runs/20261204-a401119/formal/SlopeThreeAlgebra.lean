import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SlopeThreeCount
import FleetResearch.W23.A401119.BaseInverseAS
import FleetResearch.W23.A401119.TraceOneCoord
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

theorem slope_three_dickson_product {w : K} (hw : w≠0) :
    (w+w⁻¹)*(w^3+(w^3)⁻¹)=((normOneCoord w)^2+normOneCoord w)^2 := by
  let h:=w+w⁻¹
  have square (a b : K) : (a+b)^2=a^2+b^2 := by
    change (a+b)^(2^1)=a^(2^1)+b^(2^1)
    rw [add_pow_char_pow]
  have hc : h^3=(w^3+(w⁻¹)^3)+h := calc
    h^3=h^2*h := pow_succ _ _
    _=(w^2+(w⁻¹)^2)*(w+w⁻¹) := by dsimp [h]; rw [square]
    _=(w^3+(w⁻¹)^3)+(w*w⁻¹)*h := by dsimp [h]; ring
    _=_ := by rw [mul_inv_cancel₀ hw,one_mul]
  have hd : w^3+(w^3)⁻¹=h^3+h := calc
    _=(w^3+(w⁻¹)^3)+(h+h) := by rw [CharTwo.add_self_eq_zero h,add_zero,inv_pow]
    _=_ := by rw [hc]; ring
  change h*(w^3+(w^3)⁻¹)=(h^2+h)^2
  rw [hd,square]
  ring

theorem slope_three_P_translate (h : K) : (h+1)^2+(h+1)=h^2+h := by
  have hs : (h+1)^2=h^2+1 := by
    change (h+1)^(2^1)=h^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  rw [hs]
  calc
    h^2+1+(h+1)=(h^2+h)+(1+1) := by ring
    _=_ := by rw [CharTwo.add_self_eq_zero (1:K),add_zero]

theorem slope_three_pair_from_inversion {m : ℕ} (hev : Even m) {u : K}
    (htu : asTraceSum m u=1) (htv : asTraceSum m u⁻¹=1) :
    ∃ h : K, h≠0 ∧ h+1≠0 ∧ asTraceSum m h⁻¹=1 ∧ asTraceSum m (h+1)⁻¹=1 := by
  have zeroT : asTraceSum m (0:K)=0 := by simp [asTraceSum]
  have hu : u≠0 := by
    intro e
    rw [e,zeroT] at htu
    exact zero_ne_one htu
  have hu1 : u≠1 := by
    intro e
    rw [e,asTraceSum_one_zero_even hev] at htu
    exact zero_ne_one htu
  have hden : u+1≠0 := fun e=>hu1 (CharTwo.add_eq_zero.mp e)
  let h:=(u+1)⁻¹
  have ha : h+1=u/(u+1) := calc
    h+1=(1+(u+1))/(u+1) := by rw [add_div,div_self hden,one_div]
    _=_ := by rw [add_comm u 1,←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add]
  have hi : (h+1)⁻¹=u⁻¹+1 := by
    rw [ha,inv_div,add_div,div_self hu,one_div,add_comm]
  refine ⟨h,inv_ne_zero hden,?_,?_,?_⟩
  · rw [ha]
    exact div_ne_zero hu hden
  · change asTraceSum m ((u+1)⁻¹)⁻¹=1
    rw [inv_inv,asTraceSum_add,htu,asTraceSum_one_zero_even hev,add_zero]
  · rw [hi,asTraceSum_add,htv,asTraceSum_one_zero_even hev,add_zero]

theorem slope_three_common_output {m : ℕ} {h : K} (h0 : h≠0) (h1 : h+1≠0)
    (ht : asTraceSum m h⁻¹=1) (ht' : asTraceSum m (h+1)⁻¹=1) :
    let b:=(h^2+h)^2
    b≠0 ∧ asTraceSum m b⁻¹=0 ∧ ((h+1)^2+(h+1))^2=b := by
  have hp : h^2+h≠0 := by
    rw [show h^2+h=h*(h+1) by ring]
    exact mul_ne_zero h0 h1
  have hr : asTraceSum m (h^2+h)⁻¹=0 := by
    rw [←asInverse_interior_derivative h0 h1,asTraceSum_add,ht,ht']
    exact CharTwo.add_self_eq_zero (1:K)
  refine ⟨pow_ne_zero 2 hp,?_,?_⟩
  · rw [←inv_pow,asTraceSum_square,hr,zero_pow (by decide : 2≠0)]
  · rw [slope_three_P_translate]

end MathFleet.W23.A401119
