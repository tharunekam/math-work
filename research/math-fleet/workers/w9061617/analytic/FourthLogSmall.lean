import AngularLogJet
import CoarseCanonicalLog
import FourthLogScales
import HigherDerivativeTest

namespace Fleet687.ClassicalPairs
open Finset

/-- The genuine fourth-derivative region of the canonical all-scale estimate.
The absolute constant is independent of the initial height and the truncation. -/
theorem fourth_log_small {T : ℝ} {P m : ℕ} (t1 : 1 ≤ T) (p1 : 1 ≤ P)
    (right : m < 2*P) (scale : (P:ℝ) ≤ T^((107:ℝ)/246)) :
    ‖∑ n ∈ Icc P m, É.æ (É.Ý T n)‖ ≤ 2084*Real.sqrt P*T^((27:ℝ)/164) := by
  have t : 0 < T := by linarith
  have p1r : (1:ℝ) ≤ P := by exact_mod_cast p1
  have p : 0 < (P:ℝ) := by linarith
  obtain ⟨A,B,ap,ab,final,endpoint,leading,inverse⟩ := fourth_log_scales t1 p1r scale
  have bounds {x : ℝ} (hx : x ∈ Set.Icc (P:ℝ) m) := angularLog_fourth_bounds t p1r hx.1
    (hx.2.trans (by exact_mod_cast right.le : (m:ℝ) ≤ 2*P))
  have estimate : ‖∑ n ∈ Icc P m, windowLog T n‖ / P ≤ 521*B := by
    by_cases small : A ≤ 1
    · have onehalf {x : ℝ} (hx : x ∈ Set.Icc (P:ℝ) m) : 1/2 < x := by linarith [hx.1]
      have test := higher_derivative_test (angularLogJet T) (r:=2) p1 le_rfl right.le
        (angularLog_continuous T) (μ:=16*T/(P:ℝ)^3) (λ₀:=T/(4*(P:ℝ)^4))
        (by positivity) (by positivity)
        (fun k x hx ↦ angularLog_derivative T k (onehalf hx))
        (fun x hx ↦ (bounds hx).1) (Or.inr (fun x hx ↦ (bounds hx).2))
        ap small ab (by norm_num; exact endpoint)
        (by norm_num; exact leading) (by norm_num; exact inverse)
      simpa only [angularLog_phase,show (17+126*(2:ℝ)^2)=521 by norm_num] using test
    · have count : ((Icc P m).card : ℝ) ≤ 2*P := by
        exact_mod_cast (show (Icc P m).card ≤ 2*P by rw [Nat.card_Icc]; omega)
      have sum : ‖∑ n ∈ Icc P m, windowLog T n‖ ≤ 2*P := by
        refine (norm_sum_le _ _).trans ?_
        simpa only [windowLog_norm,sum_const,nsmul_eq_mul,mul_one] using count
      have normalized := (div_le_iff₀ p).2 sum
      exact normalized.trans (by linarith)
  rw [canonical_log_sum_eq T p1]
  have total := (div_le_iff₀ p).mp estimate
  have multiply := mul_le_mul_of_nonneg_right final (show 0 ≤ 521*Real.sqrt (P:ℝ) by positivity)
  calc
    _ ≤ 521*B*P := total
    _ = (B*Real.sqrt P)*(521*Real.sqrt P) := by
      nlinarith [congrArg (fun u : ℝ ↦ B*u) (Real.sq_sqrt p.le)]
    _ ≤ _ := multiply.trans_eq (by ring)

#print axioms fourth_log_small
end Fleet687.ClassicalPairs
