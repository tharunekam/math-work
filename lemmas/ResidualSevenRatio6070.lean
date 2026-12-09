import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace ResidualSevenRatio6070

private theorem small_primes {p : ℕ} (hp : p.Prime) (hlt : p < 11) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have checked : ∀ i : Fin 11, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
  exact checked ⟨p, hlt⟩ hp

private theorem product_above_eleven (T : Finset ℕ) (h : ∀ p ∈ T, 11 ≤ p) :
    11 ^ T.card * (∏ p ∈ T, (1 + p)) ≤ 12 ^ T.card * ∏ p ∈ T, p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    have localFactor : 11 * (1 + p) ≤ 12 * p := by
      have := h p (Finset.mem_insert_self _ _)
      omega
    have rest := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (11 * (1+p)) * (11 ^ S.card * ∏ q ∈ S, (1+q)) := by ac_rfl
      _ ≤ (12 * p) * (12 ^ S.card * ∏ q ∈ S, q) := Nat.mul_le_mul localFactor rest
      _ = _ := by ac_rfl

private theorem product_of_two_large (T : Finset ℕ) (size : T.card ≤ 2)
    (h : ∀ p ∈ T, 11 ≤ p) :
    121 * (∏ p ∈ T, (1+p)) ≤ 144 * ∏ p ∈ T, p := by
  have scaled := product_above_eleven T h
  have cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases cases with z | o | t
  · rw [z] at scaled
    change 1 * (∏ p ∈ T, (1+p)) ≤ 1 * ∏ p ∈ T, p at scaled
    omega
  · rw [o] at scaled
    change 11 * (∏ p ∈ T, (1+p)) ≤ 12 * ∏ p ∈ T, p at scaled
    omega
  · rw [t] at scaled
    exact scaled

/-- Upper bound for three distinct odd prime Euler factors away from 3,
when the presence of 7 forces the support to be its singleton. -/
theorem small_prime_product_ratio (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hcard : T.card ≤ 3)
    (hseven : 7 ∈ T → T = {7}) :
    605 * (∏ p ∈ T, (1+p)) ≤ 864 * ∏ p ∈ T, p := by
  by_cases seven : 7 ∈ T
  · rw [hseven seven]
    decide
  by_cases nonempty : T.Nonempty
  · have peel (p : ℕ) (pm : p ∈ T) (five : ∀ q ∈ T.erase p, q ≠ 5) :
        605 * (∏ q ∈ T, (1+q)) ≤ 864 * ∏ q ∈ T, q := by
      have p5 : 5 ≤ p := by
        obtain ⟨prime, h2, h3⟩ := hp p pm
        by_contra! tiny
        have := small_primes prime (by omega)
        omega
      have big (q : ℕ) (hq : q ∈ T.erase p) : 11 ≤ q := by
        have qm := Finset.mem_of_mem_erase hq
        obtain ⟨prime, h2, h3⟩ := hp q qm
        have h5 := five q hq
        have h7 : q ≠ 7 := fun eqn => seven (eqn ▸ qm)
        by_contra! tiny
        have := small_primes prime tiny
        omega
      have small : (T.erase p).card ≤ 2 := by
        rw [Finset.card_erase_of_mem pm]
        omega
      have tailBound := product_of_two_large (T.erase p) small big
      have firstBound : 5 * (1+p) ≤ 6 * p := by omega
      have build := Nat.mul_le_mul firstBound tailBound
      rw [← Finset.insert_erase pm]
      rw [Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_insert (Finset.notMem_erase _ _)]
      calc
        _ = (5 * (1+p)) * (121 * ∏ q ∈ T.erase p, (1+q)) := by
          change (5*121) * _ = _
          ac_rfl
        _ ≤ (6 * p) * (144 * ∏ q ∈ T.erase p, q) := build
        _ = _ := by
          change _ = (6*144) * _
          ac_rfl
    by_cases five : 5 ∈ T
    · exact peel 5 five (fun q hq => (Finset.mem_erase.mp hq).1)
    · obtain ⟨p, hp⟩ := nonempty
      exact peel p hp (fun q hq eqn => five (eqn ▸ Finset.mem_of_mem_erase hq))
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    decide


/-- The outer equation with exceptional prime 11, multiplicity 1 and
binary budget 4 is incompatible with the bounded auxiliary support. -/
theorem eleven_core_impossible (k : ℕ) (T : Finset ℕ) (hk : 2 ≤ k)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hcard : T.card ≤ 3)
    (hseven : 7 ∈ T → T = {7})
    (balance : 11 * ((1 + 11^k) * ∏ p ∈ T, (1+p)) =
      16 * 11^k * ∏ p ∈ T, p) : False := by
  let x := 11 ^ k
  let A := ∏ p ∈ T, (1+p)
  let B := ∏ p ∈ T, p
  change 11 * ((1+x) * A) = 16 * x * B at balance
  have ratio : 605 * A ≤ 864 * B := small_prime_product_ratio T hp hcard hseven
  have pos : 0 < B := Finset.prod_induction (s := T) (fun p : ℕ => p)
    (fun n => 0 < n) (fun _ _ => Nat.mul_pos) (by decide) (fun p pm => (hp p pm).1.pos)
  have mulBound : (9680 * x) * B ≤ (9504 * (1+x)) * B := calc
    _ = 605 * (16 * x * B) := by change ((605*16)*x)*B = _; ac_rfl
    _ = 605 * (11 * ((1+x) * A)) := by rw [balance]
    _ = (11 * (1+x)) * (605 * A) := by ac_rfl
    _ ≤ (11 * (1+x)) * (864 * B) := Nat.mul_le_mul_left _ ratio
    _ = _ := by change _ = ((11*864)*(1+x))*B; ac_rfl
  have ub := Nat.le_of_mul_le_mul_right mulBound pos
  have lb : 121 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 11) hk
  omega

end ResidualSevenRatio6070
