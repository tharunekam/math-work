import PrimePathCyclotomic

/-! The interval [256/171,3/2) contains no Euler product of an all-prime
supplier path starting at three. Each branch either exceeds the upper
threshold or is bounded using the whole remaining Euler product. -/

namespace PrimePathTwo

open BranchPathGain BranchPathTail BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic

private def Gap (a b p : Nat) (ss : List Step) : Prop :=
  a * eulerNumerator p ss * 171 < b * eulerDenominator p ss * 256 ∨
  b * eulerDenominator p ss * 3 ≤ a * eulerNumerator p ss * 2

private theorem denominator_le (p : Nat) (ss : List Step) :
    eulerDenominator p ss ≤ eulerNumerator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.le_succ p
  | cons s ss ih => exact Nat.mul_le_mul (Nat.le_succ p) (ih (next s p))

private theorem more_numerator (p : Nat) (ss : List Step) :
    (p+1) * eulerDenominator p ss ≤ p * eulerNumerator p ss := by
  cases ss with
  | nil => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | cons s ss =>
    let v := next s p
    change (p+1)*(p*eulerDenominator v ss) ≤ p*((p+1)*eulerNumerator v ss)
    calc
      _ = (p*(p+1))*eulerDenominator v ss := by ac_rfl
      _ ≤ (p*(p+1))*eulerNumerator v ss := Nat.mul_le_mul_left _ (denominator_le v ss)
      _ = _ := by ac_rfl

private theorem small {a b p : Nat} (ss : List Step) (ha : 0 < a) (hp : 1 < p)
    (h : (a*171)*(p+1) ≤ (b*256)*(p-1)) : Gap a b p ss := by
  left
  have t := euler_product_strict ss hp
  apply Nat.lt_of_mul_lt_mul_right (a := p-1)
  calc
    _ = (a*171)*(eulerNumerator p ss*(p-1)) := by ac_rfl
    _ < (a*171)*(eulerDenominator p ss*(p+1)) := Nat.mul_lt_mul_of_pos_left t (by omega)
    _ = eulerDenominator p ss*((a*171)*(p+1)) := by ac_rfl
    _ ≤ eulerDenominator p ss*((b*256)*(p-1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private theorem large {a b p : Nat} (ss : List Step) (hp : 0 < p)
    (h : (b*3)*p ≤ (a*2)*(p+1)) : Gap a b p ss := by
  right
  apply Nat.le_of_mul_le_mul_right (a := p) _ hp
  calc
    _ = eulerDenominator p ss*((b*3)*p) := by ac_rfl
    _ ≤ eulerDenominator p ss*((a*2)*(p+1)) := Nat.mul_le_mul_left _ h
    _ = (a*2)*((p+1)*eulerDenominator p ss) := by ac_rfl
    _ ≤ (a*2)*(p*eulerNumerator p ss) := Nat.mul_le_mul_left _ (more_numerator p ss)
    _ = _ := by ac_rfl

private theorem extend {a b p : Nat} (s : Step) (ss : List Step)
    (h : Gap (a*(p+1)) (b*p) (next s p) ss) : Gap a b p (s::ss) := by
  simpa only [Gap, eulerNumerator, eulerDenominator, Nat.mul_assoc] using h

private theorem even_factor (s : Step) : ∃ j, factor s = 2*j := by
  refine ⟨2^s.jump*(s.sideExcess+1),?_⟩
  simp only [factor,multiplier,Nat.pow_succ]
  ac_rfl

private theorem prime_start {p : Nat} {ss : List Step} (h : AllVertices NoProperDivisor p ss) :
    NoProperDivisor p := by
  cases ss with
  | nil => exact h
  | cons s ss => exact h.1

private theorem at_257 (ss : List Step) (hall : AllVertices NoProperDivisor 257 ss) : Gap 2112 1419 257 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 257 = factor s * 257 - 1 := rfl
    by_cases big : 4 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 257)
      change 93177216 * (next s 257 + 1) ≤ 93358848 * (next s 257 - 1)
      omega
    · have opts : factor s = 2 := by omega
      have h := opts
      have hv : next s 257 = 513 := by simp only [hq,h]
      have tail := hall.2
      rw [hv] at tail ⊢
      exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))

private theorem at_43 (ss : List Step) (hall : AllVertices NoProperDivisor 43 ss) : Gap 48 33 43 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 43 = factor s * 43 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 43)
      change 361152 * (next s 43 + 1) ≤ 363264 * (next s 43 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 43 = 85 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 5 (by decide) (by decide) (by decide))
      · have hv : next s 43 = 171 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))
      · have hv : next s 43 = 257 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_257 ss tail

private theorem at_11 (ss : List Step) (hall : AllVertices NoProperDivisor 11 ss) : Gap 4 3 11 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 11 = factor s * 11 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 11)
      change 8208 * (next s 11 + 1) ≤ 8448 * (next s 11 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 11 = 21 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))
      · have hv : next s 11 = 43 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_43 ss tail
      · have hv : next s 11 = 65 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 5 (by decide) (by decide) (by decide))

private theorem at_17 (ss : List Step) (hall : AllVertices NoProperDivisor 17 ss) : Gap 4 3 17 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 17 = factor s * 17 - 1 := rfl
    by_cases big : 4 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 17)
      change 12312 * (next s 17 + 1) ≤ 13056 * (next s 17 - 1)
      omega
    · have opts : factor s = 2 := by omega
      have h := opts
      have hv : next s 17 = 33 := by simp only [hq,h]
      have tail := hall.2
      rw [hv] at tail ⊢
      exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))

private theorem at_3 (ss : List Step) (hall : AllVertices NoProperDivisor 3 ss) : Gap 1 1 3 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 3 = factor s * 3 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 3)
      change 684 * (next s 3 + 1) ≤ 768 * (next s 3 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 3 = 5 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact large _ (by decide) (by decide)
      · have hv : next s 3 = 11 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_11 ss tail
      · have hv : next s 3 = 17 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_17 ss tail

theorem gap_at_three (ss : List Step) (hall : AllVertices NoProperDivisor 3 ss) :
    eulerNumerator 3 ss * 171 < eulerDenominator 3 ss * 256 ∨
    eulerDenominator 3 ss * 3 ≤ eulerNumerator 3 ss * 2 := by
  simpa only [Gap, Nat.one_mul] using at_3 ss hall

end PrimePathTwo
