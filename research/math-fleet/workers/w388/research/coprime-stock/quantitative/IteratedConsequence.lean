import SharpSigned
import ReferenceRational

/-! At any fixed exponent strictly inside the proved interval, spending part
of the available exponent absorbs any fixed additional iterated logarithm.
This file records the square consequence for both actual catalog functions.
It does not assert new sieve input or an endpoint exponent. -/
namespace W388IteratedConsequence
open Filter
open scoped Topology Asymptotics

theorem square_denominator {a b : ℝ} (lt : a<b) :
    (fun x:ℕ => (x:ℝ)^2/(Real.log x)^b) =O[atTop]
      (fun x:ℕ => (x:ℝ)^2/((Real.log x)^a*(Real.log (Real.log x))^2)) := by
  let e := (b-a)/2
  have ep : 0<e := by dsimp [e]; linarith
  have logInf : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_atTop ep).bound (show (0:ℝ)<1 by norm_num)
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [logInf.eventually small,logInf.eventually_ge_atTop 2] with x hs hx
  let L := Real.log (x:ℝ)
  have two : 2≤L := hx
  have lp : 0<L := by linarith
  have llp : 0<Real.log L := Real.log_pos (by linarith)
  have upper : Real.log L ≤ L^e := by
    change ‖Real.log L‖ ≤ 1*‖L^e‖ at hs
    simpa only [one_mul,Real.norm_eq_abs,abs_of_pos llp,
      abs_of_pos (Real.rpow_pos_of_pos lp e)] using hs
  have powers : (L^e)^2=L^(b-a) := calc
    (L^e)^2=(L^e)^(2:ℝ) := by norm_num
    _= L^(e*2) := (Real.rpow_mul lp.le e 2).symm
    _= L^(b-a) := by congr 1; dsimp [e]; ring
  have denom : L^a*(Real.log L)^2 ≤ L^b := calc
    _ ≤ L^a*(L^e)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ llp.le upper 2) (Real.rpow_nonneg lp.le _)
    _ = L^b := by rw [powers,← Real.rpow_add lp]; congr 1; ring
  have dp : 0<L^a*(Real.log L)^2 :=
    mul_pos (Real.rpow_pos_of_pos lp _) (sq_pos_of_pos llp)
  have result := div_le_div_of_nonneg_left (sq_nonneg (x:ℝ)) dp denom
  change ‖(x:ℝ)^2/L^b‖ ≤ 1*‖(x:ℝ)^2/(L^a*(Real.log L)^2)‖
  simpa only [one_mul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg (x:ℝ)) dp.le),
    abs_of_nonneg (div_nonneg (sq_nonneg (x:ℝ)) (Real.rpow_nonneg lp.le b))] using result

theorem both_heights {s : ℝ} (pos : 0<s) (one : s<1) (margin : s<SurplusLibre687.limit) :
    ((fun x:ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x:ℕ => (x:ℝ)^2/((Real.log x)^(2+s)*(Real.log (Real.log x))^2))) ∧
    ((fun x:ℕ => (Erdos970.jacobsthalFunction x:ℝ)) =O[atTop]
      (fun x:ℕ => (x:ℝ)^2/((Real.log x)^s*(Real.log (Real.log x))^2))) := by
  obtain ⟨b,sb,small⟩ := exists_between (lt_min margin one)
  have bpos := pos.trans sb
  have bmar := (lt_min_iff.mp small).1
  have bone := (lt_min_iff.mp small).2.le
  exact ⟨(SurplusLibre687.upper_of_lt bpos bone bmar).trans
    (square_denominator (a:=2+s) (b:=2+b) (by linarith)),
    (W388SharpSigned.signed_of_lt bpos bone bmar).trans (square_denominator sb)⟩

theorem both_heights_157 :
    ((fun x:ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x:ℕ => (x:ℝ)^2/((Real.log x)^(2+(157/1000:ℝ))*(Real.log (Real.log x))^2))) ∧
    ((fun x:ℕ => (Erdos970.jacobsthalFunction x:ℝ)) =O[atTop]
      (fun x:ℕ => (x:ℝ)^2/((Real.log x)^(157/1000:ℝ)*(Real.log (Real.log x))^2))) := by
  apply both_heights (by norm_num) (by norm_num)
  simpa only [SurplusLibre687.limit,CoefficientExact687.coefficient,CoutFerme687.cost] using
    W388ReferenceRational.reference_lower

#print axioms square_denominator
#print axioms both_heights
#print axioms both_heights_157
end W388IteratedConsequence
