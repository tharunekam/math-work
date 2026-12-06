import MathFleet.W406.HorizonFreePrice

/-! Necessary cutoff bounds for TheBarLab's finite witness row.
W43, W36 and W114 supplied the original numerical witness. The lemmas
here apply to every legal choice of cutoff, horizon, exponent and prices. -/
open Finset
namespace MathFleet.W406.ForcedForest
open MathFleet.W114

/-- Sum local price lower bounds using any nonnegative fractional packing
of resources. Integral disjoint-support certificates are one special case. -/
theorem pricePacking {ι ρ : Type*} (I : Finset ι) (R : Finset ρ)
    (weight claim : ι → ℚ) (usage : ι → ρ → ℚ) (capacity price : ρ → ℚ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hp : ∀ r ∈ R, 0 ≤ price r)
    (hclaim : ∀ i ∈ I, claim i ≤ ∑ r ∈ R, usage i r * price r)
    (hcap : ∀ r ∈ R, (∑ i ∈ I, weight i * usage i r) ≤ capacity r) :
    (∑ i ∈ I, weight i * claim i) ≤ ∑ r ∈ R, capacity r * price r := by
  calc
    (∑ i ∈ I, weight i * claim i) ≤ ∑ i ∈ I, weight i * ∑ r ∈ R, usage i r * price r :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hclaim i hi) (hw i hi))
    _ = ∑ i ∈ I, ∑ r ∈ R, (weight i * usage i r) * price r := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ r ∈ R, ∑ i ∈ I, (weight i * usage i r) * price r := Finset.sum_comm
    _ = ∑ r ∈ R, (∑ i ∈ I, weight i * usage i r) * price r := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ r ∈ R, capacity r * price r :=
      Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hcap r hr) (hp r hr))

/-- An admissible Mersenne prime at or above the proposed cutoff gives a
lower bound on the exponent-dependent charge for every legal row. -/
theorem mersennePrice {b c D z H e m : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate)
    (hz : z ≤ 2^m-1) (prime : Nat.Prime (2^m-1))
    (outside : 2^m-1 ∉ ({23,137,547} : Finset ℕ)) :
    (8:ℚ)/(3*(2^m-2)) ≤ 8/(3*(2^e-2)) := by
  obtain ⟨he,_,_,_,_,hm,_,_,_⟩ := row
  have cap : e ≤ m := by
    by_contra! bigger
    have failure := hm ⟨m,bigger⟩
    change 2^m-1 < z ∨ ¬Nat.Prime (2^m-1) ∨ 2^m-1 ∈ ({23,137,547}:Finset ℕ) at failure
    exact failure.elim (fun h => (not_lt_of_ge hz) h)
      (fun h => h.elim (fun hnp => hnp prime) outside)
  have low : (4:ℚ) ≤ 2^e := by
    calc
      (4:ℚ) = 2^(2:ℕ) := by norm_num
      _ ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
  have high : (2:ℚ)^e ≤ 2^m := pow_le_pow_right₀ (by norm_num) cap
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- A lower bound on the charge at any proposed cutoff q excludes all
cutoffs at most q whenever the registered strict budget is exhausted. -/
theorem cutoffFromBudget {b c D z H e q : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate tail charge : ℚ} (row : Bounds b c D X z H e cost rate)
    (htail : z ≤ q → tail ≤ 8/(3*((2:ℚ)^e-2)))
    (hcharge : z ≤ q → charge ≤ (c:ℚ)*rate + ∑ f∈X,cost f)
    (hexhaust :
      1-((D:ℚ)/(3^(c+1)*(∏ f∈X,f):ℕ))/2-1/(2:ℚ)^100 ≤
      1/(max 2097153 (6*q-1):ℕ)+tail+charge) : q < z := by
  by_contra! small
  obtain ⟨_,_,_,_,_,_,_,_,budget⟩ := row
  have scaleLe : max 2097153 (min H (6*z-1)) ≤ max 2097153 (6*q-1) :=
    max_le_max (by rfl) (le_trans (min_le_right H _) (by omega))
  have pos : (0:ℚ) < (max 2097153 (min H (6*z-1)):ℕ) := by
    exact_mod_cast (show 0 < max 2097153 (min H (6*z-1)) from
      lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _))
  have base : (1:ℚ)/(max 2097153 (6*q-1):ℕ) ≤ 1/(max 2097153 (min H (6*z-1)):ℕ) :=
    div_le_div_of_nonneg_left (by norm_num) pos (Nat.cast_le.mpr scaleLe)
  linarith only [budget,htail small,hcharge small,hexhaust,base]

end MathFleet.W406.ForcedForest
