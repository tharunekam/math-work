prelude
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Prod
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

namespace Wheel71

def oldPrimes : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

def period : Nat := 7858321551080267055879090

def start : Nat := 64337615551415038732033333

/-- Trial division by every integer from 2 through n-1. -/
def trialPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

theorem trial_prime_iff (n : Nat) : trialPrime n ↔
    2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ d ∣ n := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hb => ?_⟩
    rcases h d hb with h | h
    · omega
    · exact h
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    by_cases early : d < 2
    · exact .inl early
    · exact .inr (h d (by omega) hd)

theorem exact_prime_list : (List.range 71).filter trialPrime = oldPrimes := by decide
theorem next_is_prime : trialPrime 71 := by decide
theorem exact_old_period : oldPrimes.prod = period := by decide

def offsets (P : Nat) : List Nat :=
  (List.range 151).filter fun i => decide ((start+i).Coprime P)

theorem old_offsets : offsets period = [0,6,148,150] := by decide
theorem new_offsets : offsets (period*71) = [0,150] := by decide
theorem middle_multiples : (start+6) % 71 = 0 ∧ (start+148) % 71 = 0 := by decide

private theorem offset_mem (P i : Nat) (hi : i ≤ 150) :
    i ∈ offsets P ↔ (start+i).Coprime P := by
  have bound : i < 151 := by omega
  simp [offsets, bound]

theorem old_unit_offset_iff (i : Nat) (hi : i ≤ 150) :
    (start+i).Coprime period ↔ i=0 ∨ i=6 ∨ i=148 ∨ i=150 := by
  rw [← offset_mem period i hi, old_offsets]
  simp

theorem new_unit_offset_iff (i : Nat) (hi : i ≤ 150) :
    (start+i).Coprime (period*71) ↔ i=0 ∨ i=150 := by
  rw [← offset_mem (period*71) i hi, new_offsets]
  simp

/-- The 71-wheel removes both successive middle old units in a full primorial step. -/
theorem ordered_primorial_collision :
    (∀ i, i ≤ 150 → ((start+i).Coprime period ↔ i=0 ∨ i=6 ∨ i=148 ∨ i=150)) ∧
    (∀ i, i ≤ 150 → ((start+i).Coprime (period*71) ↔ i=0 ∨ i=150)) ∧
    (start+6)%71 = 0 ∧ (start+148)%71 = 0 :=
  ⟨old_unit_offset_iff, new_unit_offset_iff, middle_multiples⟩

#print axioms trial_prime_iff
#print axioms exact_prime_list
#print axioms next_is_prime
#print axioms exact_old_period
#print axioms old_offsets
#print axioms new_offsets
#print axioms middle_multiples
#print axioms old_unit_offset_iff
#print axioms new_unit_offset_iff
#print axioms ordered_primorial_collision

end Wheel71
