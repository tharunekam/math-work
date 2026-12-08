import H1Physical

/-! A 25-node computation proves a four-site cover for the single rank-13 suffix
that can coexist with 20 opposite sites. The cover only uses the original
90-site progression and count definitions. -/

namespace OMA.Erdos142P21.SuffixThirteen
open FourTermInterval
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

inductive Cut where
  | leaf
  | split (i : Nat) (absent present : Cut)

def check (on off : Nat) : Cut → Bool
  | .leaf => decide (count (fun i => (permitted on).testBit i && !(off.testBit i)) 0 22 < 8)
  | .split i absent present =>
    decide (i < 22) && check on (off ||| 2^i) absent && check (on ||| 2^i) off present

def Avoid (s : Nat → Bool) (off : Nat) := ∀ i, off.testBit i = true → s i = false

theorem known_insert {s : Nat → Bool} {on i : Nat} (known : Known s on) (small : i < 90)
    (hit : s i = true) : Known s (on ||| 2^i) := by
  intro j bit
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
  rcases bit with old | eq
  · exact known j old
  · have same : j = i := by omega
    simpa only [same] using And.intro small hit

private theorem avoid_insert {s : Nat → Bool} {off i : Nat} (old : Avoid s off)
    (miss : s i = false) : Avoid s (off ||| 2^i) := by
  intro j bit
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
  rcases bit with prior | eq
  · exact old j prior
  · have same : j = i := by omega
    simpa only [same] using miss

theorem check_sound {s : Nat → Bool} (free : Free s 90) (eight : count s 0 22 = 8)
    (tree : Cut) (on off : Nat) (known : Known s on) (missing : Avoid s off)
    (ok : check on off tree = true) : False := by
  induction tree generalizing on off with
  | leaf =>
    simp only [check, decide_eq_true_eq] at ok
    have bound := count_mono (s := s)
      (t := fun i => (permitted on).testBit i && !(off.testBit i)) 0 22
      (by
        intro i lo hi chosen
        have available := supported free known i (by omega) chosen
        have clear : off.testBit i = false := by
          cases h : off.testBit i with
          | false => rfl
          | true => exact False.elim (Bool.noConfusion (chosen.symm.trans (missing i h)))
        simp [available, clear])
    omega
  | split i absent present no yes =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨room, skip⟩, take⟩
    cases h : s i with
    | false => exact no on _ known (avoid_insert missing h) skip
    | true => exact yes _ off (known_insert known (by omega) h) missing take

def exception : Nat := 2999143

def certificate : Cut :=
  (.split 12 (.split 7 (.split 2 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)) (.split 8 (.split 10 .leaf .leaf) (.split 9 (.split 10 .leaf .leaf) .leaf))) (.split 15 (.split 6 .leaf (.split 8 .leaf .leaf)) .leaf))

theorem certificate_checked : check (exception <<< 22) 58 certificate = true := by decide +kernel

theorem four_sites {s : Nat → Bool} (free : Free s 90) (eight : count s 0 22 = 8)
    (held : Known s (exception <<< 22)) :
    s 1 = true ∨ s 3 = true ∨ s 4 = true ∨ s 5 = true := by
  apply Classical.byContradiction
  intro none
  have missing : Avoid s 58 := by
    intro i bit
    change ((2^1 ||| 2^3 ||| 2^4 ||| 2^5 : Nat).testBit i) = true at bit
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
    cases hit : s i with
    | false => rfl
    | true =>
      apply False.elim
      apply none
      rcases bit with ((a | b) | c) | d
      · exact Or.inl (by simpa only [show i = 1 by omega] using hit)
      · exact Or.inr (Or.inl (by simpa only [show i = 3 by omega] using hit))
      · exact Or.inr (Or.inr (Or.inl (by simpa only [show i = 4 by omega] using hit)))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [show i = 5 by omega] using hit)))
  exact check_sound free eight certificate _ _ held missing certificate_checked

def negativeWitness : Nat := (exception <<< 22) ||| (32588937006468 <<< 45)

theorem negative_witness_free : Free negativeWitness.testBit 90 := by
  have finite : ∀ a : Fin 90, ∀ d : Fin 30, 0 < d.val → a.val + 3*d.val < 90 →
      negativeWitness.testBit a.val = true → negativeWitness.testBit (a.val+d.val) = true →
      negativeWitness.testBit (a.val+2*d.val) = true →
      negativeWitness.testBit (a.val+3*d.val) = true → False := by
    set_option maxRecDepth 16384 in
    set_option maxHeartbeats 0 in
    decide +kernel
  intro a d pos room first second third fourth
  exact finite ⟨a, by omega⟩ ⟨d, by omega⟩ pos room first second third fourth

theorem negative_witness_counts :
    count negativeWitness.testBit 22 23 = 13 ∧ count negativeWitness.testBit 45 45 = 20 := by
  decide +kernel

#print axioms negative_witness_counts
#print axioms negative_witness_free
#print axioms certificate_checked
#print axioms four_sites
end OMA.Erdos142P21.SuffixThirteen
