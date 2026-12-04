module
public import Mathlib

/-! Arithmetic bridge for the smooth-exponent obstruction.
The primitive-divisor and divisor-product inputs are explicit hypotheses.
Uncompiled research draft, not a root proof. -/

@[expose] public section
namespace W13SmoothExponent

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n → (n-j).divisors.card ≤ j+2

theorem predecessor_excess {r n A T : ℕ}
    (hA : 0 < A) (hr : A < r) (hrn : r < n)
    (he : r+T=n+2)
    (hlower : T+A < (r-A).divisors.card) :
    ¬ ShiftPass n := by
  intro pass
  have hj : 0 < n-(r-A) := by omega
  have hjn : n-(r-A) < n := by omega
  have hu := pass (n-(r-A)) hj hjn
  have heq : n-(n-(r-A))=r-A := by omega
  rw [heq] at hu
  omega

theorem multiplicative_budget_step {e q s L L' : ℕ}
    (hq : 1 ≤ q) (h : (e+1)^s+1 < L)
    (hscale : q^s*L ≤ L') : (e*q+1)^s+1 < L' := by
  have hsum : e*q+1 ≤ q*(e+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q e]
    omega
  have hpow : (e*q+1)^s ≤ (q*(e+1))^s := by gcongr
  rw [mul_pow] at hpow
  have hpos : 0 < q^s := pow_pos (by omega) _
  have hm := Nat.mul_lt_mul_of_pos_left h hpos
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

theorem power_budget_step {e q s T d : ℕ}
    (hq : 1 ≤ q) (hT : 2 ≤ T) (hg : q^s ≤ 2^d)
    (h : (e+1)^s+1 < 2^(T-2)) :
    (e*q+1)^s+1 < 2^(T+d-2) := by
  apply multiplicative_budget_step hq h
  have he : T+d-2=(T-2)+d := by omega
  rw [he, pow_add]
  calc
    q^s*2^(T-2) ≤ 2^d*2^(T-2) := Nat.mul_le_mul_right _ hg
    _ = _ := Nat.mul_comm _ _

theorem weighted_budget {a t L S : ℕ}
    (ht : 3 ≤ t) (hS : S+1 < L) (hA : 2^a ≤ 4*L) :
    (a+1)*S+2^a < (a+t+3)*L := by
  have h1 : (a+1)*S ≤ (a+1)*L :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (a+6)*L ≤ (a+t+3)*L :=
    Nat.mul_le_mul_right _ (by omega)
  have hL : 0<L := by omega
  nlinarith

theorem wheel_base_arity_ten :
    (360361 : ℕ)^10+1 < 2^190 := by norm_num

theorem wheel_steps_arity_ten :
    (2:ℕ)^10 ≤ 2^48 ∧ (3:ℕ)^10 ≤ 2^64 ∧
    (5:ℕ)^10 ≤ 2^96 ∧ (7:ℕ)^10 ≤ 2^96 ∧
    (11:ℕ)^10 ≤ 2^96 ∧ (13:ℕ)^10 ≤ 2^96 := by norm_num

#print axioms predecessor_excess
#print axioms multiplicative_budget_step
#print axioms power_budget_step
#print axioms weighted_budget
#print axioms wheel_base_arity_ten
#print axioms wheel_steps_arity_ten
end W13SmoothExponent
