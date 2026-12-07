module
prelude
public import ArithmeticCore
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.ShortPrime
open SunA154258.ConsecutiveShifts.PrimeObstructions

/-- Trial divisors need only reach b once p < (b+1)^2. -/
def shortCheck (p b : Nat) : Bool :=
  3 ≤ p && p%2 == 1 && p < (b+1)^2 &&
    (List.range (b+1)).all (fun d => d<2 || p%d != 0)

theorem shortCheck_sound (p b : Nat) (h : shortCheck p b = true) : OddPrime p := by
  simp only [shortCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨lo,odd⟩,cut⟩,trial⟩ := h
  have small (d : Nat) (hd : 2 ≤ d) (hb : d ≤ b) : p%d ≠ 0 := by
    have yes := List.all_eq_true.mp trial d (List.mem_range.mpr (by omega))
    simpa only [decide_eq_false (Nat.not_lt_of_ge hd),Bool.false_or,bne_iff_ne] using yes
  refine ⟨lo,odd,?_⟩
  intro d hd lt hz
  obtain ⟨k,prod⟩ := Nat.dvd_of_mod_eq_zero hz
  have hk : 2 ≤ k := by
    cases k with
    | zero => simp at prod; omega
    | succ k =>
      cases k with
      | zero => simp at prod; omega
      | succ k => omega
  by_cases hdsmall : d ≤ b
  · exact small d hd hdsmall hz
  · have hksmall : k ≤ b := by
      by_cases hkb : k ≤ b
      · exact hkb
      · have dl : b+1 ≤ d := by omega
        have kl : b+1 ≤ k := by omega
        have bad : (b+1)^2 ≤ p := by
          rw [prod]
          simpa only [Nat.pow_two] using Nat.mul_le_mul dl kl
        omega
    have dk : k ∣ p := ⟨d,by simpa only [Nat.mul_comm] using prod⟩
    exact small k hk hksmall (Nat.mod_eq_zero_of_dvd dk)

structure Example where
  base : Nat
  trialBound : Nat
  offsets : List Nat

def examples : List Example := [
  ⟨11,10,[0,6,12,18,50,56,96]⟩,
  ⟨11927,109,[0,6,12,32,44,60,80]⟩,
  ⟨1447,39,[0,6,12,46,52,84,96]⟩
]

theorem example_primes (e : Example) (h : e ∈ examples) (d : Nat) (hd : d ∈ e.offsets) :
    OddPrime (e.base+d) := by
  have table : examples.all (fun a => a.offsets.all (fun t =>
    shortCheck (a.base+t) a.trialBound)) = true := by decide +kernel
  exact shortCheck_sound _ _ (List.all_eq_true.mp (List.all_eq_true.mp table e h) d hd)

theorem example_sizes (e : Example) (h : e ∈ examples) :
    e.offsets.length=7 ∧ e.offsets.Nodup ∧ 11 ≤ e.base := by
  have table : examples.all (fun a => decide (a.offsets.length=7 ∧ a.offsets.Nodup ∧ 11 ≤ a.base)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table e h)

#print axioms shortCheck_sound
#print axioms example_primes
end SunA154258.ConsecutiveShifts.ShortPrime
