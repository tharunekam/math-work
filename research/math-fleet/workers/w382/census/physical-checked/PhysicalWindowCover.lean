import PhysicalMaskedDecision

namespace Erdos142Interval90.PhysicalWindowCover
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalMaskedDecision

/-- Missing points may shorten the dense window, or a smaller selected set can already bound the continuation. -/
inductive Tree
  | short (parts : List Nat)
  | bounded (proof : Certificate)
  | split (j : Nat) (off on : Tree)

def verify (a k target w off : Nat) : Tree → Bool
  | .short parts => decide (parts.sum = 33) && parts.all (fun n => decide (n ≤ 20)) &&
      decide (cost FourTermInterval.MaskCapacity.Table20.cap (availableWord w off) a parts < k)
  | .bounded cert => PhysicalMaskedDecision.check target w 0 cert
  | .split j no yes => decide (j < 90) && verify a k target w (off ||| 2^j) no &&
      verify a k target (w ||| 2^j) off yes

theorem sound {s : Nat → Bool} (free : Free s 90) (a k target : Nat) (fits : a+33 ≤ 90)
    (dense : k ≤ count s a 33) (tree : Tree) (w off : Nat) (known : Known s w)
    (missing : ∀ i, off.testBit i = true → s i = false)
    (ok : verify a k target w off tree = true) : count s 45 45 ≤ target := by
  induction tree generalizing w off with
  | short parts =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    have small (n : Nat) (mem : n ∈ parts) : n ≤ 20 :=
      of_decide_eq_true (List.all_eq_true.mp ok.1.2 n mem)
    have bound := partition_upper (word := availableWord w off)
      FourTermInterval.MaskCapacity.Table20.upper free parts a small (by omega)
      (fun i _ hi on => available_on free known missing (by omega) on)
    rw [ok.1.1] at bound
    omega
  | bounded cert => exact PhysicalMaskedDecision.sound free cert target w 0 known (by simp) ok
  | split j no yes ih0 ih1 =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases h : s j with
    | false =>
      apply ih0 w (off ||| 2^j) known _ ok.1.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact missing i old
      · subst i; exact h
    | true =>
      apply ih1 (w ||| 2^j) off _ missing ok.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact known i old
      · subst i; exact ⟨ok.1.1,h⟩

theorem split_checked {a k target w off j : Nat} {no yes : Tree} (inside : j < 90)
    (left : verify a k target w (off ||| 2^j) no = true)
    (right : verify a k target (w ||| 2^j) off yes = true) :
    verify a k target w off (.split j no yes) = true := by
  simp only [verify,inside,decide_true,left,right,Bool.and_self]

theorem root {s : Nat → Bool} (free : Free s 90) {a k target : Nat} (fits : a+33 ≤ 90)
    (dense : k ≤ count s a 33) {proof : Tree} (ok : verify a k target 0 0 proof = true) :
    count s 45 45 ≤ target :=
  sound free a k target fits dense proof 0 0 (by simp [Known]) (by simp) ok

#print axioms root
end Erdos142Interval90.PhysicalWindowCover
