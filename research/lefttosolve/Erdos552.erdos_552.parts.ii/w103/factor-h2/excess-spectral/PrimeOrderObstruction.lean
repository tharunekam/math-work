import PrimeTransitiveLeave
import PrimeCheck

/-! Ordinary primality via divisors, including p=2, and concrete prime orders. -/
namespace Ramsey552.PrimeOrderObstruction
open PrimeRelationAutos EdgePentagons RegularOrders

theorem degree_bound {p k:Nat} (prime_size:2≤p) (prime:∀d:Nat,d∣p→d=1 ∨ d=p)
    (G:Graph (Fin p)) (reg:Degree G k) (transitive:Transitive (LeaveMatrix.Leave G)) : k≤2 := by
  letI : NeZero p:=⟨by omega⟩
  by_cases two:p=2
  · have bound:=PrimeLeaveRigidity.degree_lt G reg;omega
  have odd:p%2=1 := by
    by_cases even:p%2=0
    · rcases prime 2 (Nat.dvd_of_mod_eq_zero even) with one|eq <;> omega
    · omega
  exact PrimeTransitiveLeave.degree_bound (by omega) odd (PrimeRuler.primeDivisor_of_divisors prime) G reg transitive

theorem order101 (G:Graph (Fin 101)) (reg:Degree G 8) : ¬Transitive (LeaveMatrix.Leave G) := by
  intro yes
  have low:=PrimeTransitiveLeave.degree_bound (p:=101) (by decide) (by decide)
    (PrimeCheck.divisor (by decide) (by decide)) G reg yes
  omega

theorem order103 (G:Graph (Fin 103)) (reg:Degree G 8) : ¬Transitive (LeaveMatrix.Leave G) := by
  intro yes
  have low:=PrimeTransitiveLeave.degree_bound (p:=103) (by decide) (by decide)
    (PrimeCheck.divisor (by decide) (by decide)) G reg yes
  omega

#print axioms degree_bound
#print axioms order101
#print axioms order103
end Ramsey552.PrimeOrderObstruction
