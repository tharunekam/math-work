import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SignedPowerChart
import FleetResearch.W23.A401119.SignedPositiveChart
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem inverse_monomial_evaluation {n d e:ℕ} (hn:n≠0) (hM:2^n-1∣d+e)
    (x:GaloisField 2 n) (hx:x≠0) : x^d=(x⁻¹)^e := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨r,hr⟩:=hM
  rw [inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero e hx)
  rw [←pow_add,hr,pow_mul,hp,one_pow,inv_mul_cancel₀ (pow_ne_zero e hx)]

theorem pair_power_negative_chart {n d e:ℕ} (hn:n≠0) (hM:2^n-1∣d+e)
    (x:GaloisField 2 n) (hx:x≠0) (hx1:x+1≠0) :
    (x+1)^d+x^d=pairPowerChart ((x*(x+1))⁻¹) ((x*(x+1))⁻¹) e := by
  have h : (x+1)⁻¹+x⁻¹=(x*(x+1))⁻¹:=by
    apply mul_right_cancel₀ (mul_ne_zero hx hx1)
    rw [add_mul,show (x+1)⁻¹*(x*(x+1))=((x+1)⁻¹*(x+1))*x by ring,
      show x⁻¹*(x*(x+1))=(x⁻¹*x)*(x+1) by ring,inv_mul_cancel₀ hx1,inv_mul_cancel₀ hx,
      inv_mul_cancel₀ (mul_ne_zero hx hx1),one_mul,one_mul,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [inverse_monomial_evaluation hn hM _ hx1,inverse_monomial_evaluation hn hM _ hx,pair_power_chart_identity,h]
  congr 1
  rw [mul_inv_rev]

end

end MathFleet.W23.A401119
