import H1Test

/-! In the 90-position four-term-progression problem, fourteen occupied sites among positions 22 through 44 force the opposite half to contain at most nineteen sites. The twelve suffix masks suffice even when the first 22 positions are unconstrained. -/

-- R14Basic
namespace OMA.Erdos142P21.SuffixFourteen
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns

def suffixes : List Nat :=
  [6003255, 6003259, 7033703, 7220461, 7452855, 7461431,
   7562603, 7576119, 7744743, 7744749, 7744967, 7769799]

def flags : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| flags xs

theorem member_of_bit (w : Nat) (xs : List Nat) (h : (flags xs).testBit w = true) : w ∈ xs := by
  induction xs with
  | nil => simp [flags] at h
  | cons x xs ih =>
    simp only [flags, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih h))

end OMA.Erdos142P21.SuffixFourteen

-- R14Exhaust
namespace OMA.Erdos142P21.SuffixFourteen
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem exact_table : flags suffixes = validMasks 23 14 := by decide +kernel

theorem exhaustive {s : Nat → Bool} (free : Free s 23) (size : count s 0 23 = 14) :
    mask s 0 23 ∈ suffixes := by
  apply member_of_bit
  rw [exact_table]
  exact valid_member free size

#print axioms exhaustive
end OMA.Erdos142P21.SuffixFourteen

-- R14Transfer
namespace OMA.Erdos142P21.SuffixFourteen
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns
open Erdos142Interval90.WholeRight21

theorem upper_of_suffixes (words : List Nat)
    (cover : ∀ t : Nat → Bool, Free t 23 → count t 0 23 = 14 → mask t 0 23 ∈ words)
    (bounds : ∀ w ∈ words, rightOK (w <<< 22) = true)
    {s : Nat → Bool} (free : Free s 90) (size : count s 22 23 = 14) : count s 45 45 ≤ 19 := by
  let t := fun j => s (22+j)
  have small : Free t 23 := free_translate free (by decide : 22 + 23 ≤ 90)
  have card : count t 0 23 = 14 := by
    rw [show count t 0 23 = count s (22+0) 23 from count_translate s 22 0 23]
    exact size
  have pattern := cover t small card
  have known : Known s (mask t 0 23 <<< 22) := by
    intro i hi
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨ge, bit⟩ := hi
    by_cases h : i-22 < 23
    · rw [mask_testBit t 0 23 (i-22) h] at bit
      exact ⟨by omega, by simpa only [t, Nat.zero_add, show 22+(i-22)=i by omega] using bit⟩
    · have bound := mask_bounded t 0 23
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ i-22 by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans zero))
  exact Erdos142Interval90.ImplicitNineteen.good_sound Erdos142Interval90.ShortCapacity.upper free known (bounds _ pattern)

#print axioms upper_of_suffixes
end OMA.Erdos142P21.SuffixFourteen

-- R14Case00
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation00 : rightOK (6003255 <<< 22) = true := by decide +kernel

#print axioms continuation00
end OMA.Erdos142P21.SuffixFourteen

-- R14Case01
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation01 : rightOK (6003259 <<< 22) = true := by decide +kernel

#print axioms continuation01
end OMA.Erdos142P21.SuffixFourteen

-- R14Case02
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation02 : rightOK (7033703 <<< 22) = true := by decide +kernel

#print axioms continuation02
end OMA.Erdos142P21.SuffixFourteen

-- R14Case03
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation03 : rightOK (7220461 <<< 22) = true := by decide +kernel

#print axioms continuation03
end OMA.Erdos142P21.SuffixFourteen

-- R14Case04
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation04 : rightOK (7452855 <<< 22) = true := by decide +kernel

#print axioms continuation04
end OMA.Erdos142P21.SuffixFourteen

-- R14Case05
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation05 : rightOK (7461431 <<< 22) = true := by decide +kernel

#print axioms continuation05
end OMA.Erdos142P21.SuffixFourteen

-- R14Case06
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation06 : rightOK (7562603 <<< 22) = true := by decide +kernel

#print axioms continuation06
end OMA.Erdos142P21.SuffixFourteen

-- R14Case07
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation07 : rightOK (7576119 <<< 22) = true := by decide +kernel

#print axioms continuation07
end OMA.Erdos142P21.SuffixFourteen

-- R14Case08
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation08 : rightOK (7744743 <<< 22) = true := by decide +kernel

#print axioms continuation08
end OMA.Erdos142P21.SuffixFourteen

-- R14Case09
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation09 : rightOK (7744749 <<< 22) = true := by decide +kernel

#print axioms continuation09
end OMA.Erdos142P21.SuffixFourteen

-- R14Case10
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation10 : rightOK (7744967 <<< 22) = true := by decide +kernel

#print axioms continuation10
end OMA.Erdos142P21.SuffixFourteen

-- R14Case11
namespace OMA.Erdos142P21.SuffixFourteen
open Erdos142Interval90.WholeRight21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem continuation11 : rightOK (7769799 <<< 22) = true := by decide +kernel

#print axioms continuation11
end OMA.Erdos142P21.SuffixFourteen

-- R14Join
namespace OMA.Erdos142P21.SuffixFourteen
open FourTermInterval Erdos142Interval90.WholeRight21

theorem verified_suffix_bounds (w : Nat) (hw : w ∈ suffixes) : rightOK (w <<< 22) = true := by
  simp only [suffixes, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuation00
  · exact continuation01
  · exact continuation02
  · exact continuation03
  · exact continuation04
  · exact continuation05
  · exact continuation06
  · exact continuation07
  · exact continuation08
  · exact continuation09
  · exact continuation10
  · exact continuation11

theorem upper {s : Nat → Bool} (free : Free s 90) (size : count s 22 23 = 14) : count s 45 45 ≤ 19 :=
  upper_of_suffixes suffixes (fun _ free size => exhaustive free size) verified_suffix_bounds free size

#print axioms upper
end OMA.Erdos142P21.SuffixFourteen
