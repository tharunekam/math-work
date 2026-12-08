import PrimePathBarrier
import PrimePathFiniteEuler
import PrimePathEulerLoss

/-! A forbidden vertex on the minimum-growth trajectory gives an explicit
Euler-product bound for admissible paths of *every* length. -/

namespace PrimePathBound

open BranchPathGain BranchPathTail BranchMultiplierInterval PrimePathBarrier

private theorem factor_four {s : Step} (hs : 2 < factor s) : 4 ≤ factor s := by
  have he : factor s = 2 * (2 ^ s.jump * (s.sideExcess + 1)) := by
    simp only [factor, multiplier, Nat.pow_succ]
    ac_rfl
  omega

/-- Increasing the binary scale weakens the bound. If either the input
comparison or the scale increase is strict, so is the output comparison. -/
private theorem lift_scale {N D a b t c : Nat} (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b)
    (h : N * (a * t + 1) ≤ D * (a * c))
    (hs : N * (a * t + 1) < D * (a * c) ∨ a < b) :
    N * (b * t + 1) < D * (b * c) := by
  have expand (x y : Nat) : N * (x * t + 1) * y = (N * t) * (x * y) + N * y := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    ac_rfl
  have weak : N * (b * t + 1) * a ≤ N * (a * t + 1) * b := by
    rw [expand, expand, Nat.mul_comm b a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
  apply Nat.lt_of_mul_lt_mul_right (a := a)
  have goal : N * (b * t + 1) * a < D * (a * c) * b := by
    rcases hs with hstrict | hab'
    · exact Nat.lt_of_le_of_lt weak (Nat.mul_lt_mul_of_pos_right hstrict (by omega))
    · apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right b h)
      rw [expand, expand, Nat.mul_comm b a]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab' hN) _
  calc
    _ < _ := goal
    _ = _ := by ac_rfl

private theorem numerator_pos (p : Nat) (ss : List Step) : 0 < eulerNumerator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.succ_pos _
  | cons s ss ih => exact Nat.mul_pos (Nat.succ_pos _) (ih _)

/-- If the hypothetical vertex 2^k(p−1)+1 is inadmissible, the product
along every finite admissible path is strictly less than
2^k(p+1)/(2^k(p−1)+1), even when its length exceeds k. -/
theorem euler_lt_at_forbidden {P : Nat → Prop} {p k : Nat} (ss : List Step) (hp : 1 < p)
    (hall : AllVertices P p ss) (hbad : ¬ P (2 ^ k * (p - 1) + 1)) :
    eulerNumerator p ss * (2 ^ k * (p - 1) + 1) <
      eulerDenominator p ss * (2 ^ k * (p + 1)) := by
  by_cases long : k ≤ ss.length
  · obtain ⟨pre,s,post,rfl,hk,hpre,hgt⟩ := first_departure hp long hall hbad
    let a := 2 ^ (pre.length + 1)
    have ha : a = 2 * 2 ^ pre.length := by simp [a, Nat.pow_succ, Nat.mul_comm]
    have hx := endpoint_of_factors_two pre hp hpre
    have hm := PrimePathEulerLoss.uniform_loss pre s post hp (factor_four hgt)
    dsimp only at hm
    rw [hx] at hm
    have twice : 2 * (2 ^ pre.length * (p - 1) + 1) = a * (p - 1) + 2 := by
      rw [ha, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    rw [twice, show a * (p - 1) + 2 - 1 = a * (p - 1) + 1 by omega,
        Nat.add_sub_cancel] at hm
    let path := pre ++ s :: post
    have cap : eulerNumerator p path * (a * (p - 1) + 1) <
        eulerDenominator p path * (a * (p + 1)) := by
      apply Nat.lt_of_mul_lt_mul_right (a := p - 1)
      calc
        _ = eulerNumerator p path * (p - 1) * (a * (p - 1) + 1) := by ac_rfl
        _ < _ := hm
        _ = _ := by ac_rfl
    exact lift_scale (numerator_pos p path) (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hk)
      (Nat.le_of_lt cap) (Or.inl cap)
  · have hl : 2 ^ ss.length < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lift_scale (numerator_pos p ss) (Nat.two_pow_pos _) (Nat.le_of_lt hl)
      (PrimePathFiniteEuler.finite_length_bound ss hp) (Or.inr hl)

end PrimePathBound
