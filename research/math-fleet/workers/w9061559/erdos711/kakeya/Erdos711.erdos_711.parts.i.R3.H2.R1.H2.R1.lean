import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-!
Reduce modular arithmetic-progression expansion to expansion for ordinary
integer progressions with the same direction set, length, and density bound.
The second hypothesis isolates a finite simultaneous-lifting lemma. An empty
block in a sufficiently large cyclic interval proves it without increasing
the number of occupied sites.

Green and Ruzsa, On the arithmetic Kakeya conjecture of Katz and Tao, §3,
use a related folding argument in the opposite direction.

Credit: @tharunekam.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1

/-- Ordinary finite progressions of distinct directions expand at the given
power budget. Translating a finite integer configuration allows natural sites. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∃ k b : ℕ,
    0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ),
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → a+t*(i.val+1) ∈ A) →
      D.card ≤ b*A.card

/-- Finite lifting of a small cyclic support, simultaneously for every row. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < k → ∃ p : ℕ, n < p ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ), (∀ z ∈ A, z < p) →
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A) →
      A.card ≤ n → ∃ U : Finset ℕ, U.card ≤ A.card ∧
        (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → a+t*(i.val+1) ∈ U)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H2 := by
  classical
  intro integer lifting j hj
  obtain ⟨N, quantitative⟩ := integer j hj
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, b, hk, hb, budget, expansion⟩ := quantitative n hn
  obtain ⟨p, hnp, liftSmall⟩ := lifting n k hk
  refine ⟨p, k, b, hnp, hk, hb, budget, ?_⟩
  intro D A bounded progressions
  by_contra bad
  have hD : D.card ≤ n := by simpa using (Finset.card_le_univ D)
  have hA : A.card ≤ b*A.card := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A.card hb)
  have small : A.card ≤ n := by omega
  obtain ⟨U, size, rows⟩ := liftSmall D A bounded progressions small
  exact bad ((expansion D U rows).trans (Nat.mul_le_mul_left b size))

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1
