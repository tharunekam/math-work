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

private abbrev Good (i : Nat) : Prop := i=0 ∨ i=6 ∨ i=148 ∨ i=150

private abbrev ExcludedClass (i : Nat) : Prop :=
        i%2=1 ∨
        i%3=2 ∨
        i%5=2 ∨
        i%7=4 ∨
        i%11=10 ∨
        i%13=9 ∨
        i%17=16 ∨
        i%19=13 ∨
        i%23=21 ∨
        i%29=7 ∨
        i%31=3 ∨
        i%37=27 ∨
        i%41=24 ∨
        i%43=28 ∨
        i%47=30 ∨
        i%53=13 ∨
        i%59=19 ∨
        i%61=40 ∨
        i%67=58

private def rowOK (i : Nat) : Bool := decide (Good i ∨ ExcludedClass i)

private theorem in_block {i lo len : Nat}
    (check : (List.range' lo len).all rowOK = true)
    (loBound : lo ≤ i) (hiBound : i < lo+len) : rowOK i :=
  List.all_eq_true.mp check i (List.mem_range'_1.mpr ⟨loBound,hiBound⟩)

private theorem rows (i : Nat) (hi : i ≤ 150) : rowOK i := by
  by_cases h0 : i < 16
  · exact in_block (lo := 0) (len := 16) (by decide) (by omega) (by omega)
  by_cases h16 : i < 32
  · exact in_block (lo := 16) (len := 16) (by decide) (by omega) (by omega)
  by_cases h32 : i < 48
  · exact in_block (lo := 32) (len := 16) (by decide) (by omega) (by omega)
  by_cases h48 : i < 64
  · exact in_block (lo := 48) (len := 16) (by decide) (by omega) (by omega)
  by_cases h64 : i < 80
  · exact in_block (lo := 64) (len := 16) (by decide) (by omega) (by omega)
  by_cases h80 : i < 96
  · exact in_block (lo := 80) (len := 16) (by decide) (by omega) (by omega)
  by_cases h96 : i < 112
  · exact in_block (lo := 96) (len := 16) (by decide) (by omega) (by omega)
  by_cases h112 : i < 128
  · exact in_block (lo := 112) (len := 16) (by decide) (by omega) (by omega)
  by_cases h128 : i < 144
  · exact in_block (lo := 128) (len := 16) (by decide) (by omega) (by omega)
  exact in_block (lo := 144) (len := 7) (by decide) (by omega) (by omega)

private theorem forbid {i : Nat} (unit : (start+i).Coprime period) (p r : Nat)
    (proper : 1 < p) (factor : p ∣ period) (offset : (start%p + r)%p = 0)
    (congruent : i%p = r) : False := by
  have modZero : (start+i)%p = 0 := by rw [Nat.add_mod, congruent]; exact offset
  exact Nat.not_coprime_of_dvd_of_dvd proper (Nat.dvd_of_mod_eq_zero modZero) factor unit

theorem old_unit_offset_iff (i : Nat) (hi : i ≤ 150) :
    (start+i).Coprime period ↔ i=0 ∨ i=6 ∨ i=148 ∨ i=150 := by
  constructor
  · intro unit
    have row : Good i ∨ ExcludedClass i := of_decide_eq_true (rows i hi)
    rcases row with answer | excluded
    · exact answer
    · exfalso
      rcases excluded with h2 | h3 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47 | h53 | h59 | h61 | h67
      · exact forbid unit 2 1 (by decide) (by decide) (by decide) h2
      · exact forbid unit 3 2 (by decide) (by decide) (by decide) h3
      · exact forbid unit 5 2 (by decide) (by decide) (by decide) h5
      · exact forbid unit 7 4 (by decide) (by decide) (by decide) h7
      · exact forbid unit 11 10 (by decide) (by decide) (by decide) h11
      · exact forbid unit 13 9 (by decide) (by decide) (by decide) h13
      · exact forbid unit 17 16 (by decide) (by decide) (by decide) h17
      · exact forbid unit 19 13 (by decide) (by decide) (by decide) h19
      · exact forbid unit 23 21 (by decide) (by decide) (by decide) h23
      · exact forbid unit 29 7 (by decide) (by decide) (by decide) h29
      · exact forbid unit 31 3 (by decide) (by decide) (by decide) h31
      · exact forbid unit 37 27 (by decide) (by decide) (by decide) h37
      · exact forbid unit 41 24 (by decide) (by decide) (by decide) h41
      · exact forbid unit 43 28 (by decide) (by decide) (by decide) h43
      · exact forbid unit 47 30 (by decide) (by decide) (by decide) h47
      · exact forbid unit 53 13 (by decide) (by decide) (by decide) h53
      · exact forbid unit 59 19 (by decide) (by decide) (by decide) h59
      · exact forbid unit 61 40 (by decide) (by decide) (by decide) h61
      · exact forbid unit 67 58 (by decide) (by decide) (by decide) h67
  · intro answer
    rcases answer with h0 | h6 | h148 | h150 <;> subst i <;> decide

theorem new_unit_offset_iff (i : Nat) (hi : i ≤ 150) :
    (start+i).Coprime (period*71) ↔ i=0 ∨ i=150 := by
  rw [Nat.coprime_mul_iff_right, old_unit_offset_iff i hi]
  by_cases h0 : i=0
  · subst i
    decide
  by_cases h6 : i=6
  · subst i
    decide
  by_cases h148 : i=148
  · subst i
    decide
  by_cases h150 : i=150
  · subst i
    decide
  simp [h0, h6, h148, h150]

theorem middle_multiples : (start+6) % 71 = 0 ∧ (start+148) % 71 = 0 := by decide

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
#print axioms rows
#print axioms middle_multiples
#print axioms old_unit_offset_iff
#print axioms new_unit_offset_iff
#print axioms ordered_primorial_collision

end Wheel71
