import Std.Tactic

/-! Arithmetic and incidence-count certificates for a conditional result about MO 460505.
The paper proof derives the inputs by counting fixed points, fixed lines, and plane pencils.
This file does not posit the existence of a geometry. -/

namespace MO460505

/-- A proper fixed Steiner subsystem of STS(133) has at most 66 points.
When it contains a triangle its planes have size 13. The enumerated conditions are
the Steiner condition, the number of planes through a line, and the total plane count. -/
theorem no_intermediate_subsystem :
    ∀ n : Nat, 13 < n → n ≤ 66 →
      (n % 6 = 1 ∨ n % 6 = 3) →
      (n - 3) % 10 = 0 →
      (n * (n - 1) * (n - 3)) % 1560 ≠ 0 := by
  intro n hn hb h6 h10
  have hn' : n = 33 ∨ n = 43 ∨ n = 63 := by omega
  rcases hn' with rfl | rfl | rfl <;> decide

/-- A nonidentity involution on STS(13) cannot fix more than 6 points.
Its odd line-closed fixed set has size 1 or 3 by the necessary line count. -/
theorem local_fixed_sizes (n : Nat) (hb : n ≤ 6) (ho : n % 2 = 1)
    (h6 : 6 ∣ n * (n - 1)) : n = 1 ∨ n = 3 := by
  have h : n = 1 ∨ n = 3 ∨ n = 5 := by omega
  rcases h with h | h | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim ((by decide : ¬ (6 ∣ 5 * (5 - 1))) h6)

/-- A list of even triangle weights has an even sum. -/
theorem even_weight_sum (weights : List Nat) (hw : ∀ i ∈ weights, i % 2 = 0) :
    weights.sum % 2 = 0 := by
  induction weights with
  | nil => decide
  | cons a as ih =>
    have ha := hw a (by simp)
    have hs := ih (fun i hi => hw i (by simp [hi]))
    simp only [List.sum_cons]
    omega

/-- If one point is fixed, the projected block orbits on transposition pairs
contain an even total number of opposite-sign edges. Six pairs are impossible. -/
theorem no_reverse_plane (weights : List Nat) (hw : ∀ i ∈ weights, i % 2 = 0)
    (crossEdges : weights.sum = 6 * (6 - 1) / 2) : False := by
  have h := even_weight_sum weights hw
  omega

/-- Around a point of a fixed line in an invariant 13-plane, all three
midpoint counts are positive odd numbers whose sum is five. -/
theorem local_midpoint_profile (a b c : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hs : a+b+c=5) :
    a=1 ∧ b=1 ∧ c=3 ∨ a=1 ∧ b=3 ∧ c=1 ∨ a=3 ∧ b=1 ∧ c=1 := by omega

/-- For a nonempty pencil of external invariant lines, the other members
partition into pairs: every relevant invariant plane contains three members. -/
theorem pencil_parity (d pairCount externalLines conjugatePairs : Nat)
    (pairCover : d = 1 + 2 * pairCount)
    (conjugation : externalLines = d + 2 * conjugatePairs) :
    externalLines % 2 = 1 := by omega

/-- At 133 points a fixed 13-plane has 60 external lines through each point,
contradicting the pencil parity as soon as one has an external invariant line. -/
theorem exclude_fixed_plane (d pairCount conjugatePairs : Nat)
    (pairCover : d = 1 + 2 * pairCount)
    (conjugation : (133 - 13) / 2 = d + 2 * conjugatePairs) : False := by
  have h := pencil_parity d pairCount ((133-13)/2) conjugatePairs pairCover conjugation
  omega

/-- For m = 8s+5 the number of pairs of transposition pairs is odd.
This is the obstruction to a single fixed point in any such plane. -/
theorem obstruct_singleton_in_extension (s : Nat) :
    ((2*s+1)*(4*s+1)) % 2 = 1 := by
  rw [Nat.mul_mod]
  have ha : (2*s+1) % 2 = 1 := by omega
  have hb : (4*s+1) % 2 = 1 := by omega
  rw [ha, hb]

#print axioms obstruct_singleton_in_extension
#print axioms no_intermediate_subsystem
#print axioms local_fixed_sizes
#print axioms no_reverse_plane
#print axioms even_weight_sum
#print axioms local_midpoint_profile
#print axioms pencil_parity
#print axioms exclude_fixed_plane

end MO460505
