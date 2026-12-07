module
prelude
public import ShortPrime
public import Init.Data.List.Nat.Prod
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.LocalFactors
open SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.ShortPrime

/-- Number of different offsets modulo p. Negation permutes residue classes. -/
def occupied (e : Example) (p : Nat) : Nat :=
  (e.offsets.map (fun d => d%p)).eraseDups.length

def smallPrimes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]

def wheel (e : Example) (ps : List Nat) : Nat :=
  (ps.map (fun p => p - occupied e p)).prod

def family (i : Fin 3) : Example := examples.get i

theorem no_large_collision (e : Example) (he : e ∈ examples)
    (p : Nat) (hp : OddPrime p) (hlarge : 37 < p) : occupied e p = 7 := by
  by_cases bounded : p < 97
  · have table : examples.all (fun row => (List.range 97).all (fun q =>
        q≤37 || !primeCheck q || occupied row q == 7)) = true := by decide +kernel
    have entry := List.all_eq_true.mp (List.all_eq_true.mp table e he) p (List.mem_range.mpr bounded)
    simpa [Nat.not_le_of_lt hlarge, (primeCheck_iff p).mpr hp] using entry
  · have table : examples.all (fun row => row.offsets.all (fun d => d≤96) &&
        row.offsets.eraseDups.length == 7) = true := by decide +kernel
    have facts := List.all_eq_true.mp table e he
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at facts
    have fixed : e.offsets.map (fun d => d%p) = e.offsets := by
      calc e.offsets.map (fun d => d%p) = e.offsets.map id := by
             apply List.map_congr_left
             intro d hd
             have db := of_decide_eq_true (List.all_eq_true.mp facts.1 d hd)
             exact Nat.mod_eq_of_lt (by omega)
           _ = e.offsets := List.map_id _
    simp only [occupied, fixed, facts.2]

theorem wheel_split (e : Example) (he : e ∈ examples) (extra : List Nat)
    (h : ∀ p ∈ extra, OddPrime p ∧ 37<p) :
    wheel e (smallPrimes ++ extra) = wheel e smallPrimes * (extra.map (fun p => p-7)).prod := by
  unfold wheel
  rw [List.map_append, List.prod_append_nat]
  congr 1
  exact congrArg List.prod (List.map_congr_left (fun p hp => by
    rw [no_large_collision e he p (h p hp).1 (h p hp).2]))

/-- Exact ratios of the finite local factors for any common list of additional large primes. -/
theorem relative_wheels (extra : List Nat) (h : ∀ p ∈ extra, OddPrime p ∧ 37<p) :
    10710 * wheel (family 1) (smallPrimes++extra) = 4433 * wheel (family 0) (smallPrimes++extra) ∧
    833 * wheel (family 2) (smallPrimes++extra) = 858 * wheel (family 0) (smallPrimes++extra) := by
  have finite : 10710*wheel (family 1) smallPrimes = 4433*wheel (family 0) smallPrimes ∧
      833*wheel (family 2) smallPrimes = 858*wheel (family 0) smallPrimes := by decide +kernel
  have split (i : Fin 3) := wheel_split (family i) (List.get_mem _ _) extra h
  rw [split 1, split 0, split 2]
  simp only [← Nat.mul_assoc]
  exact And.intro (congrArg (fun n => n*(extra.map (fun p => p-7)).prod) finite.1)
      (congrArg (fun n => n*(extra.map (fun p => p-7)).prod) finite.2)

#print axioms no_large_collision
#print axioms relative_wheels
end SunA154258.ConsecutiveShifts.LocalFactors
