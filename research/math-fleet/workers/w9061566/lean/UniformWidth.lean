import BasisWidth
import RepresentationCount

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- If each finite prefix of an asymptotic basis has a width-W program at
a fixed block radix at least twice W², then its ordered representation counts
have no global bound. The programs need not be uniform in the length. -/
theorem no_uniform_cap {B W : Nat} (wpos : 0 < W) (large : 2 * W^2 ≤ B)
    (A : Nat → Prop) (lo : Nat)
    (basis : ∀ s, lo ≤ s → ∃ x y, A x ∧ A y ∧ x + y = s)
    (programs : ∀ t : Nat, ∃ (p : Program) (start : Nat), layers p = t ∧ valid B p ∧
      (∀ x, x < B^(t+1) → A x → runs B W p start x) ∧
      (∀ x, runs B W p start x → A x)) :
    ∀ M, ¬ Bounded A M := by
  intro M cap
  let K := (2*B-1)^M.log2*M
  let t := lo+K+1
  let c := (W^t)^2
  have bp : 0 < B := by have : 0 < W^2 := Nat.pow_pos wpos; omega
  have cp : 0 < c := Nat.pow_pos (Nat.pow_pos wpos)
  obtain ⟨p, start, ht, hg, hc, hs⟩ := programs t
  have localCap : Bounded (runs B W p start) M := by
    intro n s f g h hi
    apply cap n s f g _ hi
    intro i hi
    obtain ⟨hl,hr,he⟩ := h i hi
    exact ⟨hs _ hl, hs _ hr, he⟩
  have upper := basisWidth bp A lo (B^(t+1)) basis p hg start hc localCap
  rw [ht] at upper
  change B^(t+1)-lo ≤ c*K at upper
  have eqPow : 2^t*c = (2*W^2)^t := by
    dsimp [c]
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t 2]
  have lower : 2^t*c ≤ B^(t+1) := calc
    2^t*c = (2*W^2)^t := eqPow
    _ ≤ B^t := Nat.pow_le_pow_left large t
    _ ≤ B^(t+1) := by
      rw [Nat.pow_succ B t]
      simpa using Nat.mul_le_mul_left (B^t) (show 1 ≤ B by omega)
  have htbig : lo+K+1 ≤ 2^t := by
    have h : t < 2^t := Nat.lt_two_pow_self
    change t ≤ 2^t
    omega
  have lmul : lo ≤ lo*c := by
    simpa using Nat.mul_le_mul_left lo (show 1 ≤ c by omega)
  have hmul := Nat.mul_le_mul_right c htbig
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm K c] at hmul
  omega

#print axioms no_uniform_cap

/-- Arbitrarily large multiplicities occur beyond every fixed target sum. -/
theorem frequently_of_no_cap (A : Nat → Prop) (uncap : ∀ M, ¬ Bounded A M) :
    ∀ threshold cutoff : Nat, ∃ s, cutoff ≤ s ∧ threshold ≤ repCount A s := by
  intro threshold cutoff
  apply Classical.byContradiction
  intro missing
  apply uncap (max threshold cutoff)
  apply (bounded_iff_repCount A _).mpr
  intro s
  by_cases hs : cutoff ≤ s
  · have small : ¬ threshold ≤ repCount A s := fun h => missing ⟨s, hs, h⟩
    exact Nat.le_trans (by omega : repCount A s ≤ threshold) (Nat.le_max_left _ _)
  · have short : repCount A s ≤ s+1 := by
      classical
      simpa [repCount,leftSummands] using
        (List.length_filter_le (p := fun x => decide (A x ∧ A (s-x))) (l := List.range (s+1)))
    exact Nat.le_trans (by omega : repCount A s ≤ cutoff) (Nat.le_max_right _ _)

#print axioms frequently_of_no_cap
end Erdos28.DigitProgram
