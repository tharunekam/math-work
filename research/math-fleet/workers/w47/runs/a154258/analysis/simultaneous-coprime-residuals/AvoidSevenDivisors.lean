import SevenEightCoprime
import SevenEightObstructions

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat A154258.Five

/-- At most one point in a pairwise coprime family is hit by each prescribed
divisor greater than one. The divisors may repeat and need not be prime. -/
theorem blocked_count {k m b : Nat} (r : Fin k → Nat)
    (coprime : ∀ i j, i < j → Coprime (r i) (r j))
    (d : Fin m → Nat) (large : ∀ j, 1 < d j)
    (index : Fin b → Fin k) (distinct : Function.Injective index)
    (hits : ∀ i, ∃ j, d j ∣ r (index i)) : b ≤ m := by
  choose color divides using hits
  have injective : Function.Injective color := by
    intro i j same
    by_contra neq
    have ne : index i ≠ index j := fun e => neq (distinct e)
    have both : Coprime (r (index i)) (r (index j)) := by
      rcases lt_or_gt_of_ne ne with before | after
      · exact coprime _ _ before
      · exact (coprime _ _ after).symm
    have right := divides j
    rw [← same] at right
    have gcdDiv := Nat.dvd_gcd (divides i) right
    rw [both.gcd_eq_one] at gcdDiv
    have lo := large (color i)
    have hi := Nat.le_of_dvd Nat.one_pos gcdDiv
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective color injective

theorem avoids_of_candidateConclusion {k m limit n : Nat} (less : m < k)
    (existsRows : CandidateConclusion k limit n) : AvoidsDivisors m limit n := by
  classical
  obtain ⟨h, valid, pairs⟩ := existsRows
  intro d large
  by_cases safe : ∃ i, ∀ j, ¬ d j ∣ n - h i
  · obtain ⟨i, possible⟩ := safe
    obtain ⟨eligible, bound, size, odd⟩ := valid i
    exact ⟨h i, eligible, bound, size, odd, possible⟩
  · push Not at safe
    have count := blocked_count (fun i => n - h i) (fun i j b => (pairs i j b).2)
      d large id Function.injective_id safe
    omega

theorem avoids_six_divisors (n : Nat) (large : 69 ≤ n) : AvoidsDivisors 6 1211 n :=
  avoids_of_candidateConclusion (by decide : 6 < 7) (seven_coprime_candidates n large)

theorem avoids_seven_divisors (n : Nat) (large : 92 ≤ n) : AvoidsDivisors 7 2038 n :=
  avoids_of_candidateConclusion (by decide : 7 < 8) (eight_coprime_candidates n large)

#print axioms blocked_count
#print axioms avoids_seven_divisors
#print axioms cannot_avoid_seven_at_91
end A154258.ResidueCertificate
