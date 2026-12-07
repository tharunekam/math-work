import IndependentPhases

namespace Erdos203Work.PeriodicDiagonal.CertResidueCounterexample

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Binary exponentiation with its bit-width supplied by the certificate. This
generalizes the 45-bit helper in the worker's LucasCounterexample module. -/
private def lowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, n =>
    let q := lowBits s (n/2)
    if n%2=0 then q+q else q+q+1

private def binPow {G : Type*} [Monoid G] (g : G) : ℕ → ℕ → G
  | 0, _ => 1
  | s+1, n =>
    let z := binPow g s (n/2)
    if n%2=0 then z*z else z*z*g

private theorem binPow_spec {G : Type*} [Monoid G] (g : G) (s n : ℕ) :
    g ^ lowBits s n = binPow g s n := by
  induction s generalizing n with
  | zero => simp [lowBits,binPow]
  | succ s ih =>
    simp only [lowBits,binPow]
    split <;> simp [pow_add,ih]

private theorem power_one {G : Type*} [Monoid G] (g : G) (s n : ℕ)
    (hn : lowBits s n = n) (h : binPow g s n = 1) : g^n = 1 := by
  simpa only [hn,h] using binPow_spec g s n

private theorem power_ne_one {G : Type*} [Monoid G] (g : G) (s n : ℕ)
    (hn : lowBits s n = n) (h : binPow g s n ≠ 1) : g^n ≠ 1 := by
  simpa only [← binPow_spec,hn] using h

private theorem node1 : Nat.Prime 277597 := by
  let g : ZMod 277597 := 2
  apply lucas_primality 277597 g
  · exact power_one g 19 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (277597 - 1 : ℕ) = 2 * (2 * (3 * (3 * (11 * (701))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 701)] at hd
    rcases hd with h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 19 _ (by decide) (by decide)

private theorem node2 : Nat.Prime 293142433 := by
  let g : ZMod 293142433 := 5
  apply lucas_primality 293142433 g
  · exact power_one g 29 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (293142433 - 1 : ℕ) = 2 * (2 * (2 * (2 * (2 * (3 * (11 * (277597))))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq node1] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 29 _ (by decide) (by decide)

private theorem node3 : Nat.Prime 397541 := by
  let g : ZMod 397541 := 2
  apply lucas_primality 397541 g
  · exact power_one g 19 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (397541 - 1 : ℕ) = 2 * (2 * (5 * (11 * (13 * (139))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 139)] at hd
    rcases hd with h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 19 _ (by decide) (by decide)

private theorem node4 : Nat.Prime 795083 := by
  let g : ZMod 795083 := 2
  apply lucas_primality 795083 g
  · exact power_one g 20 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (795083 - 1 : ℕ) = 2 * (397541) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq node3] at hd
    rcases hd with h | h <;> subst q <;>
      exact power_ne_one g 20 _ (by decide) (by decide)

private theorem node5 : Nat.Prime 11882358008567 := by
  let g : ZMod 11882358008567 := 5
  apply lucas_primality 11882358008567 g
  · exact power_one g 44 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (11882358008567 - 1 : ℕ) = 2 * (17 * (23 * (29 * (659 * (795083))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 23),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 659),
      Nat.prime_dvd_prime_iff_eq hq node4] at hd
    rcases hd with h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 44 _ (by decide) (by decide)

private theorem node6 : Nat.Prime 441041 := by
  let g : ZMod 441041 := 3
  apply lucas_primality 441041 g
  · exact power_one g 19 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (441041 - 1 : ℕ) = 2 * (2 * (2 * (2 * (5 * (37 * (149)))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 37),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 149)] at hd
    rcases hd with h | h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 19 _ (by decide) (by decide)

private theorem node7 : Nat.Prime 2646247 := by
  let g : ZMod 2646247 := 3
  apply lucas_primality 2646247 g
  · exact power_one g 22 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (2646247 - 1 : ℕ) = 2 * (3 * (441041)) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq node6] at hd
    rcases hd with h | h | h <;> subst q <;>
      exact power_ne_one g 22 _ (by decide) (by decide)

private theorem node8 : Nat.Prime 183706547 := by
  let g : ZMod 183706547 := 2
  apply lucas_primality 183706547 g
  · exact power_one g 28 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (183706547 - 1 : ℕ) = 2 * (2053 * (44741)) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2053),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 44741)] at hd
    rcases hd with h | h | h <;> subst q <;>
      exact power_ne_one g 28 _ (by decide) (by decide)

private theorem node9 : Nat.Prime 251893 := by
  let g : ZMod 251893 := 2
  apply lucas_primality 251893 g
  · exact power_one g 18 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (251893 - 1 : ℕ) = 2 * (2 * (3 * (3 * (6997)))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 6997)] at hd
    rcases hd with h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 18 _ (by decide) (by decide)

private theorem node10 : Nat.Prime 6045433 := by
  let g : ZMod 6045433 := 5
  apply lucas_primality 6045433 g
  · exact power_one g 23 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (6045433 - 1 : ℕ) = 2 * (2 * (2 * (3 * (251893)))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq node9] at hd
    rcases hd with h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 23 _ (by decide) (by decide)

private theorem node11 : Nat.Prime 10211755875093719 := by
  let g : ZMod 10211755875093719 := 7
  apply lucas_primality 10211755875093719 g
  · exact power_one g 54 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (10211755875093719 - 1 : ℕ) = 2 * (11 * (307 * (383 * (653 * (6045433))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 307),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 383),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 653),
      Nat.prime_dvd_prime_iff_eq hq node10] at hd
    rcases hd with h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 54 _ (by decide) (by decide)

private theorem node12 : Nat.Prime 34990525490892268172917921037 := by
  let g : ZMod 34990525490892268172917921037 := 2
  apply lucas_primality 34990525490892268172917921037 g
  · exact power_one g 95 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (34990525490892268172917921037 - 1 : ℕ) = 2 * (2 * (4663 * (183706547 * (10211755875093719)))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 4663),
      Nat.prime_dvd_prime_iff_eq hq node8,
      Nat.prime_dvd_prime_iff_eq hq node11] at hd
    rcases hd with h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 95 _ (by decide) (by decide)

private theorem node13 : Nat.Prime 740748584869577535806236238323185113 := by
  let g : ZMod 740748584869577535806236238323185113 := 3
  apply lucas_primality 740748584869577535806236238323185113 g
  · exact power_one g 120 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (740748584869577535806236238323185113 - 1 : ℕ) = 2 * (2 * (2 * (2646247 * (34990525490892268172917921037)))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq node7,
      Nat.prime_dvd_prime_iff_eq hq node12] at hd
    rcases hd with h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 120 _ (by decide) (by decide)

private theorem node14 : Nat.Prime 371547757041002632887462665690376119399987374155408882010993 := by
  let g : ZMod 371547757041002632887462665690376119399987374155408882010993 := 5
  apply lucas_primality 371547757041002632887462665690376119399987374155408882010993 g
  · exact power_one g 198 _ (by decide) (by decide)
  · intro q hq hd
    have hf : (371547757041002632887462665690376119399987374155408882010993 - 1 : ℕ) = 2 * (2 * (2 * (2 * (3 * (3 * (293142433 * (11882358008567 * (740748584869577535806236238323185113)))))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq node2,
      Nat.prime_dvd_prime_iff_eq hq node5,
      Nat.prime_dvd_prime_iff_eq hq node13] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;>
      exact power_ne_one g 198 _ (by decide) (by decide)

/-- The 26-phase residue achieving the two-thirds bound is itself excluded by (4,2). -/
theorem at_four_two : (2^4*3^2*certResidue+1).Prime := by
  change Nat.Prime 371547757041002632887462665690376119399987374155408882010993
  exact node14

theorem fails_whole_grid : ¬ (∀ k l : ℕ, ¬ (2^k*3^l*certResidue+1).Prime) := by
  intro h
  exact h 4 2 at_four_two

end Erdos203Work.PeriodicDiagonal.CertResidueCounterexample
