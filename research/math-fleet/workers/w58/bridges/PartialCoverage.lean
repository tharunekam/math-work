import EmptySquare

/-!
# Empty squares supported on a specified set of cube directions

If every empty square uses two directions in S, its rooted, ordered count is
bounded by the number of such ordered pairs times the number of base vertices.
-/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.PartialCoverage

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (v : Cube n) (i : Fin n) := Function.update v i (!v i)

def emptyAt {n : ℕ} (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : Prop :=
  ¬ H.Adj v (flip v i) ∧
  ¬ H.Adj (flip v j) (flip (flip v i) j) ∧
  ¬ H.Adj v (flip v j) ∧
  ¬ H.Adj (flip v i) (flip (flip v i) j)

def EmptyDirectionsIn {n : ℕ} (H : SimpleGraph (Cube n)) (s : Finset (Fin n)) : Prop :=
  ∀ (v : Cube n) (i j : Fin n), i ≠ j → emptyAt H v i j → i ∈ s ∧ j ∈ s

theorem empty_count_le {n : ℕ} (H : SimpleGraph (Cube n)) (s : Finset (Fin n))
    (h : EmptyDirectionsIn H s) :
    EmptySquare.emptyCount H ≤ 2 ^ n * (s.card * (s.card - 1)) := by
  classical
  let P : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter (fun p => p.1 ≠ p.2)
  let Q : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  change ((univ ×ˢ P).filter (fun q => emptyAt H q.1 q.2.1 q.2.2)).card ≤ _
  calc
    _ ≤ ((univ : Finset (Cube n)) ×ˢ Q).card := by
      apply card_le_card
      rintro ⟨v, i, j⟩ hq
      obtain ⟨hp, he⟩ := mem_filter.mp hq
      have hij : i ≠ j := (mem_filter.mp (mem_product.mp hp).2).2
      exact mem_product.mpr ⟨mem_univ v, mem_filter.mpr ⟨mem_product.mpr (h v i j hij he), hij⟩⟩
    _ = _ := by
      rw [card_product, card_univ, show Q.card = _ from OMA.R_Erdos86_erdos_86_R2.card_distinct_pairs s]
      simp [Cube, Fintype.card_pi]

theorem degree_bound {n : ℕ} (H : SimpleGraph (Cube n)) (s : Finset (Fin n))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) (h : EmptyDirectionsIn H s) :
    4 * (EmptySquare.meanDegree H - (n : ℝ) / 2) ^ 2 ≤
      (n : ℝ) + (s.card * (s.card - 1) : ℕ) := by
  have e : (EmptySquare.emptyCount H : ℝ) ≤ (2 : ℝ) ^ n * (s.card * (s.card - 1) : ℕ) := by
    exact_mod_cast empty_count_le H s h
  have hb := EmptySquare.empty_square_bound H hH hfree
  have hn : 0 < (2 : ℝ) ^ n := by positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [e, hb]

end MathFleet.W58.PartialCoverage

#print axioms MathFleet.W58.PartialCoverage.empty_count_le
#print axioms MathFleet.W58.PartialCoverage.degree_bound
