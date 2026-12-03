import ChooseBridge
import Mathlib.Algebra.Polynomial.Coeff

namespace MO121687.Scalar
open Finset Polynomial

/-- The original expression after setting one input to P and the other m inputs to Q. -/
noncomputable def oneExceptional (m : ℕ) (P Q : ℝ[X]) : ℝ[X] :=
  (C (1/((m:ℝ)+1)) * (P^(m+1) + C (m:ℝ)*Q^(m+1)))^(2*m) -
  C (1/2:ℝ)*(P^(2*m)+Q^(2*m)) *
    (C (1/2:ℝ)*(P^2*Q^(2*(m-1))+Q^(2*m)))^m

noncomputable def polyAvg (b r : ℕ) (F : ℕ → ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (r+1), C (mass b r k) * F k

private theorem binomial_poly (b r : ℕ) (A B : ℝ[X]) :
    (C (1/((b:ℝ)+1))*(A+C (b:ℝ)*B))^r =
      polyAvg b r (fun k => A^k*B^(r-k)) := by
  rw [mul_pow, add_pow A, mul_sum]
  unfold polyAvg
  apply sum_congr rfl
  intro k _
  simp only [mass, div_eq_mul_inv, one_mul, ← inv_pow, map_mul, map_pow,
    Polynomial.C_eq_natCast, mul_pow]
  ring

private theorem polyAvg_congr {b r : ℕ} {F G : ℕ → ℝ[X]}
    (h : ∀ k, k ≤ r → F k = G k) : polyAvg b r F = polyAvg b r G :=
  sum_congr rfl fun k hk => congrArg (C (mass b r k) * ·) (h k (mem_range_succ_iff.mp hk))

private theorem polyAvg_const_mul (b r : ℕ) (P : ℝ[X]) (F : ℕ → ℝ[X]) :
    P*polyAvg b r F = polyAvg b r (fun k => P*F k) := by
  simp only [polyAvg, mul_sum, mul_left_comm]

private theorem polyAvg_coeff (b r : ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (polyAvg b r (fun j => (X+1)^(v j))).coeff k = avg b r (fun j => ((v j).choose k : ℝ)) := by
  simp [polyAvg,avg,Polynomial.coeff_X_add_one_pow]

noncomputable def faceMeasure (m : ℕ) (v : ℕ → ℕ) : ℝ[X] :=
  polyAvg m (2*m) (fun j => (X+1)^v ((m+1)*j)) -
  C (1/2:ℝ)*(polyAvg 1 m (fun j => (X+1)^v (2*j)) +
             polyAvg 1 m (fun j => (X+1)^v (2*j+2*m)))

private theorem faceMeasure_coeff (m : ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (faceMeasure m v).coeff k = gap m (fun a => ((v a).choose k : ℝ)) := by
  simp only [faceMeasure,gap,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_add,
    polyAvg_coeff]
  ring

private theorem exceptional_high (m : ℕ) :
    oneExceptional m (X+1) 1 = faceMeasure m id := by
  let T : ℝ[X] := X+1
  let R := polyAvg 1 m (fun j => T^(2*j))
  have hl : (C (1/((m:ℝ)+1))*(T^(m+1)+C (m:ℝ)))^(2*m) =
      polyAvg m (2*m) (fun j => T^((m+1)*j)) := by
    simpa [←pow_mul] using binomial_poly m (2*m) (T^(m+1)) 1
  have hr : (C (1/2:ℝ)*(T^2+1))^m = R := by
    calc
      _ = polyAvg 1 m (fun k => (T^2)^k*(1:ℝ[X])^(m-k)) := by
        simpa [one_add_one_eq_two] using binomial_poly 1 m (T^2) 1
      _ = R := by
        apply polyAvg_congr
        intro k _
        rw [one_pow,mul_one,←pow_mul]
  have hshift : polyAvg 1 m (fun j => T^(2*j+2*m)) = T^(2*m)*R := by
    dsimp only [R]
    rw [polyAvg_const_mul]
    apply polyAvg_congr
    intro k _
    rw [pow_add,mul_comm]
  unfold oneExceptional faceMeasure
  simp only [one_pow,mul_one,id_eq]
  rw [hl,hr,hshift]
  ring

private theorem exceptional_low {m : ℕ} (hm : 1 ≤ m) :
    oneExceptional m 1 (X+1) = faceMeasure m (fun a => (m+1)*(2*m)-a) := by
  let T : ℝ[X] := X+1
  let D := (m+1)*(2*m)
  let R := polyAvg 1 m (fun j => T^(D-(2*j+2*m)))
  have hl : (C (1/((m:ℝ)+1))*(1+C (m:ℝ)*T^(m+1)))^(2*m) =
      polyAvg m (2*m) (fun j => T^(D-(m+1)*j)) := by
    calc
      _ = polyAvg m (2*m) (fun j => (1:ℝ[X])^j*(T^(m+1))^(2*m-j)) := by
        simpa using binomial_poly m (2*m) 1 (T^(m+1))
      _ = _ := by
        apply polyAvg_congr
        intro j _
        simp only [one_pow,one_mul,←pow_mul,Nat.mul_sub,D]
  have hr : (C (1/2:ℝ)*(T^(2*(m-1))+T^(2*m)))^m = R := by
    calc
      _ = polyAvg 1 m (fun j => (T^(2*(m-1)))^j*(T^(2*m))^(m-j)) := by
        simpa [one_add_one_eq_two] using binomial_poly 1 m (T^(2*(m-1))) (T^(2*m))
      _ = _ := by
        apply polyAvg_congr
        intro j hj
        rw [←pow_mul,←pow_mul,←pow_add]
        congr 1
        have h : 2*(m-1)*j + 2*m*(m-j) + (2*j+2*m) = D := by
          calc
            _ = 2*((m-1)+1)*j + 2*m*(m-j)+2*m := by ring
            _ = 2*m*(j+(m-j))+2*m := by rw [Nat.sub_add_cancel hm]; ring
            _ = D := by rw [Nat.add_sub_of_le hj]; dsimp [D]; ring
        omega
  have hshift : polyAvg 1 m (fun j => T^(D-2*j)) = T^(2*m)*R := by
    dsimp only [R]
    rw [polyAvg_const_mul]
    apply polyAvg_congr
    intro j hj
    rw [← pow_add]
    congr 1
    have : 4*m ≤ D := by dsimp [D]; nlinarith [Nat.mul_le_mul_left m hm]
    omega
  unfold oneExceptional faceMeasure
  simp only [one_pow,one_mul]
  rw [hl,hr,hshift]
  ring

/-- Every coefficient of both one-exceptional specializations is nonnegative
for arbitrary n=m+1≥4 and arbitrary degree k. -/
theorem oneExceptional_coeff_nonneg {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    0 ≤ (oneExceptional m (X+1) 1).coeff k ∧
    0 ≤ (oneExceptional m 1 (X+1)).coeff k := by
  rw [exceptional_high, exceptional_low (by omega),faceMeasure_coeff,faceMeasure_coeff]
  exact both_choose_gaps hm k

#print axioms binomial_poly
#print axioms oneExceptional_coeff_nonneg
end MO121687.Scalar
