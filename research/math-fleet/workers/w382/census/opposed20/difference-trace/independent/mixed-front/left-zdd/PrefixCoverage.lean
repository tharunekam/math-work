import AvailabilityCatalogue
import HighNearCore
import TruthSelections

namespace FourTermInterval.LeftZdd
open FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue (available permitted ValidScore)
open FourTermInterval.ForwardCapped (Rule propagate propagate_sound)

def tailScore (cap : Nat → Nat) (start length banned : Nat) : Nat :=
  if length ≤ 23 then cap (block (available 45 banned) start length) else length

theorem score_valid {cap : Nat → Nat} (oracle : Oracle 23 cap) : ValidScore 45 (tailScore cap) := by
  intro s free start length banned room absent
  by_cases small : length ≤ 23
  · rw [tailScore,if_pos small]
    exact block_upper (word := available 45 banned) oracle free room small
      (fun i _ hi on => permitted (by omega) absent on)
  · simpa only [tailScore,if_neg small] using count_le s start length

def violates (rows : List (Nat × Nat)) (p : Nat) : Bool :=
  rows.any fun r => decide (0 < r.2 ∧ r.1+3*r.2 < 22) &&
    p.testBit r.1 && p.testBit (r.1+r.2) && p.testBit (r.1+2*r.2) && p.testBit (r.1+3*r.2)

theorem prefix_clear {s : Nat → Bool} (free : Free s 45) (rows : List (Nat × Nat)) :
    violates rows (mask s 0 22) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨⟨a,d⟩,_,hit⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨geom,b0⟩,b1⟩,b2⟩,b3⟩ := hit
  have read (j : Nat) (h : j<22) : (mask s 0 22).testBit j = s j := by
    simpa only [Nat.zero_add] using mask_testBit s 0 22 j h
  exact free a d geom.1 (by omega) ((read a (by omega)).symm.trans b0)
    ((read (a+d) (by omega)).symm.trans b1) ((read (a+2*d) (by omega)).symm.trans b2)
    ((read (a+3*d) geom.2).symm.trans b3)

theorem mask_append (s : Nat → Bool) (a n m : Nat) :
    mask s a (n+m) = mask s a n + 2^n * mask s (a+n) m := by
  induction n generalizing a with
  | zero => simp [mask]
  | succ n ih =>
    have same : a+1+n = a+(n+1) := by omega
    rw [Nat.succ_add,mask,mask,ih (a+1),same,Nat.pow_succ,Nat.mul_add]
    have mult (v : Nat) : 2 * (2^n * v) = (2^n * 2) * v := by ac_rfl
    rw [mult]
    omega

def prefixTest (cap : Nat → Nat) (accept : Nat → Bool) (rows : List (Nat × Nat))
    (initial : List (Rule 45)) (rules : Nat → List (Rule 45)) (p : Nat) : Bool :=
  let n := count p.testBit 0 22
  if n < 7 ∨ violates rows p = true then true else
    AvailabilityCatalogue.classify (tailScore cap) accept rules 23 22 p (propagate p initial 0) p (21-n)

theorem prefix_complete {cap : Nat → Nat} (oracle : Oracle 23 cap) (accept : Nat → Bool)
    (rows : List (Nat × Nat)) (initial : List (Rule 45)) (rules : Nat → List (Rule 45))
    {s : Nat → Bool} (free : Free s 45) (weight : count s 0 45 = 21)
    (checked : prefixTest cap accept rows initial rules (mask s 0 22) = true) :
    accept (mask s 0 45) = true := by
  let p := mask s 0 22
  have known (j : Nat) (bit : p.testBit j = true) : s j = true := by
    by_cases inside : j<22
    · have read : p.testBit j = s j := by simpa only [p,Nat.zero_add] using mask_testBit s 0 22 j inside
      exact read.symm.trans bit
    · have small : p < 2^22 := Erdos142Interval90.TruthColumns.mask_bounded s 0 22
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 22 ≤ j by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans off))
  have same : count p.testBit 0 22 = count s 0 22 := by
    apply count_agree
    intro j _ hj
    simpa only [p,Nat.zero_add] using mask_testBit s 0 22 j (by omega)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at split
  have lim := HighNear.far23_upper (free_translate free (by decide : 22+23 ≤ 45))
  have tr := count_translate s 22 0 23
  change count (fun i => s (22+i)) 0 23 = count s 22 23 at tr
  have clear : violates rows p = false := prefix_clear free rows
  have live : ¬(count p.testBit 0 22 < 7 ∨ violates rows p = true) := by
    rintro (und | bad)
    · omega
    · exact Bool.noConfusion (bad.symm.trans clear)
  change prefixTest cap accept rows initial rules p = true at checked
  simp only [prefixTest,if_neg live] at checked
  have absent := propagate_sound (prior:=p) free known initial 0 (by simp)
  have found := AvailabilityCatalogue.complete rules free (score_valid oracle s free)
    23 22 p (propagate p initial 0) p (21-count p.testBit 0 22) (by decide)
    known absent (by omega) checked
  have code := mask_append s 0 22 23
  change mask s 0 45 = p + 2^22 * mask s 22 23 at code
  simpa only [code] using found

theorem all_prefixes {cap : Nat → Nat} (oracle : Oracle 23 cap) (accept : Nat → Bool)
    (rows : List (Nat × Nat)) (initial : List (Rule 45)) (rules : Nat → List (Rule 45))
    (checked : ∀ p, p<2^22 → prefixTest cap accept rows initial rules p = true)
    {s : Nat → Bool} (free : Free s 45) (weight : count s 0 45 = 21) :
    accept (mask s 0 45) = true :=
  prefix_complete oracle accept rows initial rules free weight
    (checked _ (Erdos142Interval90.TruthColumns.mask_bounded s 0 22))

#print axioms all_prefixes
end FourTermInterval.LeftZdd
