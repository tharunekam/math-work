import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13NeighborBudget

def N (P : ℤ) : ℤ := 452*(504*P^2+1)^2+52

theorem neighbor_identity (P h : ℤ) :
    N P-N h = 455616*(P^2-h^2)*(252*(P^2+h^2)+1) := by
  unfold N
  ring

theorem common_dvd_neighbor (P h d : ℤ)
    (hx : d ∣ P^2-h^2) (hc : d ∣ 252*(P^2+h^2)+1) :
    d ∣ 504*h^2+1 := by
  rcases hx with ⟨x,hx⟩
  rcases hc with ⟨c,hc⟩
  refine ⟨c-252*x, ?_⟩
  calc
    504*h^2+1 = (252*(P^2+h^2)+1)-252*(P^2-h^2) := by ring
    _ = d*(c-252*x) := by rw [hc,hx]; ring

theorem minus_square_mod11 : ∀ p : Fin 11, p ≠ 0 →
    ∀ x : Fin 11, ((x : ℕ)^2+(p : ℕ)^2)%11 ≠ 0 := by decide

-- Numerical bridge, independent of the number-theoretic derivation of the budget.
theorem budget_cap (a b c d k : ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b)
    (h : 2*(a+7)*(b+3)*(c+2)*(d+2)*2^k ≤ 115271354) :
    2 + (if c=0 then 0 else 1) + (if d=0 then 0 else 1) + k ≤ 21 := by
  by_cases hc : c=0 <;> by_cases hd : d=0
  · simp only [hc,hd,if_true] at h ⊢
    by_contra! hn
    have hk : 20 ≤ k := by omega
    have hp : 320*2^20 ≤ 2*(a+7)*(b+3)*(0+2)*(0+2)*2^k := by gcongr
    omega
  · simp only [hc,hd,if_true,if_false] at h ⊢
    have hd' : 1 ≤ d := by omega
    by_contra! hn
    have hk : 19 ≤ k := by omega
    have hp : 480*2^19 ≤ 2*(a+7)*(b+3)*(0+2)*(d+2)*2^k := by gcongr
    omega
  · simp only [hc,hd,if_true,if_false] at h ⊢
    have hc' : 1 ≤ c := by omega
    by_contra! hn
    have hk : 19 ≤ k := by omega
    have hp : 480*2^19 ≤ 2*(a+7)*(b+3)*(c+2)*(0+2)*2^k := by gcongr
    omega
  · simp only [hc,hd,if_false] at h ⊢
    have hc' : 1 ≤ c := by omega
    have hd' : 1 ≤ d := by omega
    by_contra! hn
    have hk : 18 ≤ k := by omega
    have hp : 720*2^18 ≤ 2*(a+7)*(b+3)*(c+2)*(d+2)*2^k := by gcongr
    omega

-- The minimum equality budget rules out every further factor ≥ 4/3.
theorem equality_no_extra_multiplier : 3*115271354 < (4:ℕ)*720*2^17 := by decide

#print axioms neighbor_identity
#print axioms common_dvd_neighbor
#print axioms minus_square_mod11
#print axioms budget_cap
#print axioms equality_no_extra_multiplier
end W13NeighborBudget
