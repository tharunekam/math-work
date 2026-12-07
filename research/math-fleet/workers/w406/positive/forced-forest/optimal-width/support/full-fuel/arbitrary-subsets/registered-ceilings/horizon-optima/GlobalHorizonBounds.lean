import MathFleet.W406.NecessaryCutoff

/-! Bounds on all legal price rows, independent of their cutoff. -/
open Finset
namespace MathFleet.W406.ForcedForest
open MathFleet.W114

theorem smallHorizonBudget {b D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b 0 D X z H e cost rate) (low : H ≤ 2097153) :
    (1:ℚ)/2097153 + 8/(3*((2:ℚ)^e-2)) + (∑ f∈X,cost f) <
       1-((D:ℚ)/(3^(0+1)*(∏ f∈X,f):ℕ))/2-1/(2:ℚ)^100 := by
  obtain ⟨_,_,_,_,_,_,_,_,budget⟩ := row
  have same : max 2097153 (min H (6*z-1)) = 2097153 :=
    max_eq_left ((min_le_left H _).trans low)
  simpa only [same,Nat.cast_zero,zero_mul,zero_add,Nat.cast_ofNat] using budget

theorem sumFloor {b c D z H e top : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) (cap : H ≤ top) :
    (∑ _f ∈ X,(2:ℚ)/((top:ℚ)-1)) ≤ ∑ f ∈ X,cost f := by
  obtain ⟨_,low,_,_,floors,_,_,_,_⟩ := row
  have positive : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  have smaller : (2:ℚ)/((top:ℚ)-1) ≤ 2/((H:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr positive)
      (sub_le_sub_right (Nat.cast_le.mpr cap) 1)
  exact Finset.sum_le_sum fun f member => smaller.trans (floors f member)

theorem tail_at_least {b c D z H e m : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) (cap : e ≤ m) :
    (8:ℚ)/(3*(2^m-2)) ≤ 8/(3*(2^e-2)) := by
  obtain ⟨he,_,_,_,_,_,_,_,_⟩ := row
  have low : (4:ℚ) ≤ 2^e := calc
    (4:ℚ) = 2^(2:ℕ) := by norm_num
    _ ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
  have upper : (2:ℚ)^e ≤ 2^m := pow_le_pow_right₀ (by norm_num) cap
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [low])
    (by linarith only [upper])

theorem tail_nonnegative {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (_row : Bounds b c D X z H e cost rate) :
    (0:ℚ) ≤ 8/(3*((2:ℚ)^e-2)) := by
  obtain ⟨he,_,_,_,_,_,_,_,_⟩ := _row
  have large : (2:ℚ)^1 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : (0:ℚ) ≤ 2^e-2 := by simpa only [pow_one,sub_nonneg] using large
  positivity

private def smallFactor (q : ℕ) : Bool :=
  [3,7,31,47].any fun d => decide (1 < d ∧ d < q ∧ q % d = 0)

private theorem smallFactor_sound {q : ℕ} (h : smallFactor q = true) : ¬q.Prime := by
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp h
  obtain ⟨lt,gt,rem⟩ : 1 < d ∧ d < q ∧ q%d=0 := of_decide_eq_true test
  intro prime
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero rem) with eq | eq <;> omega

theorem mersenneBelow27 (k : Fin 27) :
    2^k.val-1 < 524288 ∨ ¬Nat.Prime (2^k.val-1) ∨
      2^k.val-1 ∈ ({23,137,547}:Finset ℕ) := by
  have check : ∀ i : Fin 27, (2^i.val-1:ℕ) < 524288 ∨ smallFactor (2^i.val-1) = true := by
    decide +kernel
  rcases check k with low | factor
  · exact Or.inl low
  · exact Or.inr (Or.inl (smallFactor_sound factor))

theorem prime524287 : Nat.Prime 524287 := by norm_num

end MathFleet.W406.ForcedForest
