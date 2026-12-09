import NatFibProgressions
import DuplicateScanAll

namespace A154258.MinimumPeriod

open A154258.SquareProgression A154258.DuplicateProfiles A154258.CollisionProgressions

set_option maxRecDepth 65000
set_option maxHeartbeats 0

def evenClasses : List Nat :=
  [4478202, 4572912, 15226884, 31018884, 36786324, 39585582,
   45585114, 49353522, 57320544, 73972452, 74067162, 89427402,
   92320824, 98400744, 100923222, 115206204, 117091164, 131695614,
   134414484, 148596792, 151356192, 159512802, 169906794, 178017162]

private def factors : List Nat := [2, 3, 5, 7, 11, 31, 41, 61]
private def smallShifts : List Nat := [9, 14, 17, 22, 30, 59]

private def rowCheck (r : Nat) : Bool :=
  scan 179096610 r factors 240 (window 179096610 0) &&
    smallShifts.all (fun d => badShift 179096610 r d factors)

private theorem everyRow : evenClasses.all rowCheck = true := by decide +kernel

private theorem periodReturn : residues 179096610 240 = residues 179096610 0 := by decide +kernel

/-- Each listed residue excludes a repeated legal prime on the whole progression. -/
theorem unique_prime_indices {n p s t b u : Nat} (hp : p.Prime) (ho : Odd p)
    (member : n % 179096610 ∈ evenClasses)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hb : 2 ≤ b) (hu : 2 ≤ u)
    (ad : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1)
    (bd : Nat.fib b % 2 = 1 ∨ Nat.fib u % 2 = 1)
    (one : p + Nat.fib s + Nat.fib t ^ 2 = n)
    (two : p + Nat.fib b + Nat.fib u ^ 2 = n) : s = b ∧ t = u := by
  let r := n % 179096610
  have ok : rowCheck r = true := (List.all_eq_true.mp everyRow) r member
  obtain ⟨orbit, small⟩ := Bool.and_eq_true.mp ok
  have ss (d : Nat) (h : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
      badShift 179096610 r d factors = true := by
    apply (List.all_eq_true.mp small) d
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ls := scan_all (by decide : 0 < 240) (by decide) periodReturn orbit
  have hp2 : 2 < p := by
    obtain ⟨j,hj⟩ := ho
    have h := hp.two_le
    omega
  have hprime (q : Nat) (gt : 1 < q) (hd : q ∣ p) : q = p := by
    rcases (Nat.prime_def.mp hp).2 q hd with h | h
    · omega
    · exact h
  apply unique_on_progression ss ls (by decide) (rfl : n % 179096610 = r) hp2 hprime hs ht hb hu
  · simpa only [CollisionClassification.admissible, NatFibCollision.fib_eq] using ad
  · simpa only [CollisionClassification.admissible, NatFibCollision.fib_eq] using bd
  · simpa only [NatFibProgressions.value_standard, Nat.add_assoc] using one
  · simpa only [NatFibProgressions.value_standard, Nat.add_assoc] using two

theorem number_of_distinct_even_classes : evenClasses.length = 24 ∧ evenClasses.Nodup := by decide +kernel

#print axioms unique_prime_indices
#print axioms number_of_distinct_even_classes
end A154258.MinimumPeriod
