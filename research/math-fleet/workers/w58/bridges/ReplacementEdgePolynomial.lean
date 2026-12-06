import RowReplacementEdges
import VacancyPrice
import MultilinearRounding

/-! The linear edge contribution to the score of a parity-row replacement.
The constant input scales the original excess. Boolean inputs compute the
excess of the corresponding deterministic replacement. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers MathFleet.W58.RowReplacement
open MathFleet.W58.VacancyPrice MathFleet.W58.MultilinearRounding

namespace MathFleet.W58.ReplacementEdgePolynomial

variable {n : ℕ}

noncomputable def edgePart (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (((rowMass G i : ℝ) - 2^(n-1 : ℕ)) / ((n : ℝ)*2^n)) * x i

private theorem normalized (hn : 2 ≤ n) (e : ℝ) :
    (2*e - (n : ℝ)*2^(n-1 : ℕ)) / ((n : ℝ)*2^n) =
      e / ((n : ℝ)*2^(n-1 : ℕ)) - 1/2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : (2 : ℝ)^n = 2^(n-1 : ℕ)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [pow_succ]
  rw [hp]
  field_simp [hn']

/-- Uniform retention by a real parameter multiplies the edge excess by it. -/
theorem edgePart_constant (hn : 2 ≤ n) (G : SimpleGraph (Cube n)) (hG : G ≤ hypercube n)
    (t : ℝ) : edgePart G (fun _ => t) = t * excess G := by
  have hm : (∑ i : Fin n, (rowMass G i : ℝ)) = 2*(G.edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_rowMass G hG
  have hs : (∑ i : Fin n, ((rowMass G i : ℝ) - 2^(n-1 : ℕ))) =
      2*(G.edgeSet.ncard : ℝ) - (n : ℝ)*2^(n-1 : ℕ) := by
    rw [Finset.sum_sub_distrib, hm]
    simp [nsmul_eq_mul]
  unfold edgePart excess
  rw [← Finset.sum_mul, ← Finset.sum_div, hs, normalized hn]
  ring

/-- At a subset indicator, the linear polynomial is the exact excess of its
actual row replacement. No subgraph assumption is needed for the input. -/
theorem edgePart_binary (hn : 2 ≤ n) (G : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    edgePart G (fun i => if i ∈ S then 1 else 0) = excess (graph G S) := by
  have heq : edgePart G (fun i => if i ∈ S then 1 else 0) =
      edgePart (graph G S) (fun _ => 1) := by
    unfold edgePart
    apply Finset.sum_congr rfl
    intro i _
    rw [rowMass_graph hn G S i]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [heq, edgePart_constant hn (graph G S) (graph_le G S) 1, one_mul]

/-- Each term is a weighted singleton monomial. -/
theorem edgePart_interpolates (G : SimpleGraph (Cube n)) : Interpolates (edgePart G) := by
  intro x hx i t ht
  have h := weighted_sum_interpolates (Finset.univ : Finset (Fin n))
      (fun i => ((rowMass G i : ℝ) - 2^(n-1 : ℕ)) / ((n : ℝ)*2^n))
      (fun i => ({i} : Finset (Fin n)))
  simpa [edgePart] using h x hx i t ht

#print axioms edgePart_constant
#print axioms edgePart_binary
#print axioms edgePart_interpolates

end MathFleet.W58.ReplacementEdgePolynomial
