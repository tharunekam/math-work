prelude
import RamseyRankOneClique
import RamseyPaleyCliqueGain

namespace Erdos77PaleyRankOne

open Lean.Grind Erdos77GaussianPivots Erdos77FactorRigidity Erdos77SignedPairs
open Erdos77GreedyIndependence (edges)

def index (x : Nat) : Fin 17 := ⟨x%17, Nat.mod_lt _ (by decide)⟩

/-- Unordered off-diagonal disagreement count on the actual seventeen vertices.
Either incorrect scalar orientation marks the pair. All diagonal entries are free. -/
noncomputable def paleyErrors {K : Type} [Field K] (M : Fin 17 → Fin 17 → K) : Nat :=
  errorCount graph (fun x y => M (index x) (index y)) (vertices 17)

private theorem marked_clique_offdiag {K : Type} [Field K] (C : Nat → Bool) {x y : Nat}
    (ne : x≠y) : marked graph (cliqueMatrix (K:=K) C) x y=wrongClique C x y := by
  classical
  unfold marked
  rw [graph_sym y x]
  cases a : C x <;> cases b : C y <;> cases c : graph x y <;>
    simp [cliqueMatrix,wrongClique,a,b,c,ne,Field.zero_ne_one,Ne.symm Field.zero_ne_one]

theorem clique_error_count {K : Type} [Field K] (C : Nat → Bool) :
    errorCount graph (cliqueMatrix (K:=K) C) (vertices 17) = edges (wrongClique C) (vertices 17) := by
  unfold errorCount
  apply Int.ofNat_inj.mp
  rw [← triangle_edges,← triangle_edges]
  apply triangle_congr
  intro i _ j hj
  rw [marked_clique_offdiag C (by omega : i≠j)]

/-- Every field factorization with at most one scalar product incurs sixty
or more unordered errors on the Paley graph, for every choice of diagonal. -/
theorem paley_rank_one_lower {K : Type} [Field K] (M : Fin 17 → Fin 17 → K)
    (h : FactorRankAtMost 1 M) : 60≤paleyErrors M := by
  obtain ⟨F,G,h⟩ := h
  let P := fun x y : Nat => M (index x) (index y)
  have hp : FactorRankAtMost 1 P := ⟨fun x => F (index x),fun x => G (index x),fun x y => h _ _⟩
  obtain ⟨C,bound⟩ := rank_one_clique_replacement graph graph_sym P hp
  have s := bound (vertices 17)
  rw [clique_error_count C] at s
  exact Nat.le_trans (clique_errors_lower C) s

/-- The same explicit subset attains the minimum in every characteristic. -/
theorem paley_rank_one_attained (K : Type) [Field K] :
    ∃ M : Fin 17 → Fin 17 → K, FactorRankAtMost 1 M ∧ paleyErrors M=60 := by
  let C := fun i : Fin 17 => witness i.val
  refine ⟨cliqueMatrix C,cliqueMatrix_rank_one C,?_⟩
  have eq (x : Nat) : C (index x)=witness x := by simp [C,index,witness]
  have matrix : (fun x y => cliqueMatrix (K:=K) C (index x) (index y))=cliqueMatrix (K:=K) witness := by
    funext x y
    simp only [cliqueMatrix,eq]
  unfold paleyErrors
  rw [matrix,clique_error_count,witness_sixty]

end Erdos77PaleyRankOne

#print axioms Erdos77PaleyRankOne.clique_error_count
#print axioms Erdos77PaleyRankOne.paley_rank_one_lower
#print axioms Erdos77PaleyRankOne.paley_rank_one_attained
