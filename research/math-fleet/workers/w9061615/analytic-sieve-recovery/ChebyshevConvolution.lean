import ChebyshevRatio

namespace Fleet687.ChebyshevStep

open Finset ArithmeticFunction

private noncomputable abbrev M := ArithmeticFunction.vonMangoldt

theorem factorial_log_sum {N n : ℕ} (hn : n ≤ N) :
    Real.log (n.factorial:ℝ) = ∑ d ∈ range (N+1), ((n/d:ℕ):ℝ)*M d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (by omega)
    have same : (range (N+1)).filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_range,Nat.mem_divisors]
      constructor
      · intro h
        exact ⟨h.2,by omega⟩
      · intro h
        exact ⟨by have term := Nat.le_of_dvd (by omega : 0<n+1) h.1; omega,h.1⟩
    have logN : (∑ d ∈ range (N+1), if d ∣ n+1 then M d else 0) = Real.log ((n+1:ℕ):ℝ) := by
      rw [← Finset.sum_filter,same]
      exact ArithmeticFunction.vonMangoldt_sum
    have terms (d : ℕ) : (((n+1)/d:ℕ):ℝ)*M d =
        (if d∣n+1 then M d else 0) + ((n/d:ℕ):ℝ)*M d := by
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← logN,old,
        ← sum_add_distrib]
    exact sum_congr rfl (fun d _ => (terms d).symm)

/-- The padded five-factor logarithm has the Chebyshev staircase as every coefficient. -/
theorem staircase_sum (m : ℕ) :
    (∑ d ∈ range (30*m+1), (staircase (30*m/d):ℝ)*M d) =
      Real.log ((30*m).factorial:ℝ)-Real.log ((15*m).factorial:ℝ)-
      Real.log ((10*m).factorial:ℝ)-Real.log ((6*m).factorial:ℝ)+Real.log (m.factorial:ℝ) := by
  have divs (d k q : ℕ) (eq : (30*m)/k=q) : (30*m/d)/k=q/d := by
    rw [←eq,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d k]
  rw [factorial_log_sum (N:=30*m) (by omega : 30*m≤30*m),
      factorial_log_sum (N:=30*m) (by omega : 15*m≤30*m),
      factorial_log_sum (N:=30*m) (by omega : 10*m≤30*m),
      factorial_log_sum (N:=30*m) (by omega : 6*m≤30*m),
      factorial_log_sum (N:=30*m) (by omega : m≤30*m)]
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [staircase,divs d 2 (15*m) (by omega),divs d 3 (10*m) (by omega),
    divs d 5 (6*m) (by omega),divs d 30 m (by omega)]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, sub_mul, add_mul]

private theorem padded_psi {N n : ℕ} (hn : n ≤ N) :
    Chebyshev.psi n = ∑ d ∈ range (N+1), if d ≤ n then M d else 0 := by
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,←Finset.sum_filter]
  have h : (range (N+1)).filter (fun d => d≤n) = Icc 0 n := by
    ext i
    simp only [mem_filter,mem_range,mem_Icc,Nat.zero_le,true_and]
    omega
  rw [h]

theorem psi_shell (m : ℕ) :
    Chebyshev.psi ((30*m : ℕ):ℝ) - Chebyshev.psi ((5*m : ℕ):ℝ) ≤
      ∑ d ∈ range (30*m+1), (staircase (30*m/d):ℝ)*M d := by
  rw [padded_psi (N:=30*m) (by omega : 30*m≤30*m),
    padded_psi (N:=30*m) (by omega : 5*m≤30*m),←sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  have top : d≤30*m := by have := mem_range.mp hd; omega
  rw [if_pos top]
  by_cases small : d≤5*m
  · rw [if_pos small,sub_self]
    have sign : (0:ℤ) ≤ staircase (30*m/d) := by
      rcases staircase_zero_or_one (30*m/d) with h|h <;> omega
    exact mul_nonneg (by exact_mod_cast sign) (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
  · have dpos : 0<d := by omega
    have ratioLow : 1≤30*m/d := Nat.div_pos top dpos
    have ratioHigh : 30*m/d<6 := (Nat.div_lt_iff_lt_mul dpos).mpr (by omega)
    rw [if_neg small,sub_zero,staircase_first_five ratioLow ratioHigh]
    norm_num

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.factorial_log_sum
#print axioms Fleet687.ChebyshevStep.staircase_sum
#print axioms Fleet687.ChebyshevStep.psi_shell
