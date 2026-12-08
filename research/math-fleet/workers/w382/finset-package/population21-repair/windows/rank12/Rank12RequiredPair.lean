import H1Rank13FourSites

namespace OMA.Erdos142P21.SuffixTwelve
open FourTermInterval
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve
open SuffixThirteen (Cut Avoid known_insert)

def cutCheck (threshold on off : Nat) : Cut → Bool
  | .leaf => decide (count (fun i => (permitted on).testBit i && !(off.testBit i)) 0 22 < threshold)
  | .split i absent present =>
    decide (i < 22) && cutCheck threshold on (off ||| 2^i) absent &&
      cutCheck threshold (on ||| 2^i) off present

theorem avoid_insert {s : Nat → Bool} {off i : Nat} (old : Avoid s off)
    (miss : s i = false) : Avoid s (off ||| 2^i) := by
  intro j bit
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
  rcases bit with prior | eq
  · exact old j prior
  · simpa only [show j=i by omega] using miss

theorem cut_sound {s : Nat → Bool} (free : Free s 90) {k : Nat} (needed : k ≤ count s 0 22)
    (tree : Cut) (on off : Nat) (held : Known s on) (missing : Avoid s off)
    (ok : cutCheck k on off tree = true) : False := by
  induction tree generalizing on off with
  | leaf =>
    simp only [cutCheck, decide_eq_true_eq] at ok
    have bound := count_mono (s := s)
      (t := fun i => (permitted on).testBit i && !(off.testBit i)) 0 22 (by
        intro i lo hi hit
        have avail := supported free held i (by omega) hit
        have clear : off.testBit i = false := by
          cases h : off.testBit i with
          | false => rfl
          | true => exact False.elim (Bool.noConfusion (hit.symm.trans (missing i h)))
        simp [avail, clear])
    omega
  | split i absent present no yes =>
    simp only [cutCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨room, skip⟩, take⟩
    cases h : s i with
    | false => exact no on _ held (avoid_insert missing h) skip
    | true => exact yes _ off (known_insert held (by omega) h) missing take

def suffix : Nat := 749931
def badSingletons : Nat := 145887
def outside : Nat := 4048416
def certificate : Cut := (.split 12 (.split 6 (.split 0 .leaf (.split 1 .leaf (.split 2 .leaf .leaf))) (.split 0 .leaf (.split 2 .leaf .leaf))) (.split 0 .leaf (.split 4 .leaf .leaf)))

theorem checked11 : cutCheck 9 (suffix <<< 22) (outside ||| 2^11) certificate = true := by decide +kernel
theorem checked13 : cutCheck 9 (suffix <<< 22) (outside ||| 2^13) certificate = true := by decide +kernel

theorem outside_bits (i : Nat) (hit : outside.testBit i = true) : i < 22 ∧ badSingletons.testBit i = false := by
  by_cases small : i < 22
  · have all : ∀ j : Fin 22, outside.testBit j.val = true → badSingletons.testBit j.val = false := by decide +kernel
    exact ⟨small, all ⟨i,small⟩ hit⟩
  · have upper : outside < 2^22 := by decide
    have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le upper
      (Nat.pow_le_pow_right Nat.zero_lt_two (show 22 ≤ i by omega)))
    exact False.elim (Bool.noConfusion (hit.symm.trans zero))

theorem required_pair {s : Nat → Bool} (free : Free s 90) (nine : 9 ≤ count s 0 22)
    (held : Known s (suffix <<< 22))
    (remaining : ∀ i, i < 22 → s i = true → badSingletons.testBit i = true) :
    s 11 = true ∧ s 13 = true := by
  have avoid : Avoid s outside := by
    intro i hit
    obtain ⟨small,clear⟩ := outside_bits i hit
    cases chosen : s i with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((remaining i small chosen).symm.trans clear))
  constructor
  · cases h : s 11 with
    | true => rfl
    | false => exact False.elim (cut_sound free nine certificate _ _ held (avoid_insert avoid h) checked11)
  · cases h : s 13 with
    | true => rfl
    | false => exact False.elim (cut_sound free nine certificate _ _ held (avoid_insert avoid h) checked13)

#print axioms checked11
#print axioms checked13
#print axioms required_pair
end OMA.Erdos142P21.SuffixTwelve
