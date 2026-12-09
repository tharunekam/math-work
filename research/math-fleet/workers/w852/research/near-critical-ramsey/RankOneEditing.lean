import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace RankOneEditing

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Nonzero row i and nonzero column j force a nonzero intersection at rank ≤1. -/
theorem nonzero_intersection (M : Matrix ι ι K) (hr : M.rank ≤ 1) {i j : ι}
    (row : ∃ a, M i a ≠ 0) (col : ∃ b, M b j ≠ 0) : M i j ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := row
  obtain ⟨b, hb⟩ := col
  intro hz
  let rr : Fin 2 → ι := ![i,b]
  let cc : Fin 2 → ι := ![a,j]
  let B := M.submatrix rr cc
  have det : B.det ≠ 0 := by
    simpa [B, rr, cc, Matrix.det_fin_two, Matrix.submatrix, hz] using mul_ne_zero ha hb
  have small : B.rank ≤ 1 := (M.rank_submatrix_le rr cc).trans hr
  rw [Matrix.rank_of_det_ne_zero det, Fintype.card_fin] at small
  omega

def active (M : Matrix ι ι K) (i : ι) : Prop :=
  (∃ a, M i a ≠ 0) ∧ (∃ b, M b i ≠ 0)

/-- The diagonal in this representative is one on the clique and zero elsewhere. -/
def cliqueMatrix (S : ι → Prop) [DecidablePred S] : Matrix ι ι K :=
  fun i j => if S i ∧ S j then 1 else 0

theorem clique_rank (S : ι → Prop) [DecidablePred S] :
    (cliqueMatrix (K := K) S).rank ≤ 1 := by
  classical
  let L : Matrix ι (Fin 1) K := fun i _ => if S i then 1 else 0
  let R : Matrix (Fin 1) ι K := fun _ j => if S j then 1 else 0
  have product : cliqueMatrix (K := K) S = L * R := by
    ext i j
    by_cases hi : S i <;> by_cases hj : S j <;>
      simp [cliqueMatrix, L, R, Matrix.mul_apply, hi, hj]
  rw [product]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_width L)

/-- Rounding preserves every unordered pair which was correct in both
orientations. The original field elements and diagonal entries are arbitrary. -/
theorem rounded_pair (M : Matrix ι ι K) (hr : M.rank ≤ 1) (i j : ι)
    (p : Prop) [Decidable p]
    (hij : M i j = if p then 1 else 0) (hji : M j i = if p then 1 else 0) :
    p ↔ active M i ∧ active M j := by
  constructor
  · intro hp
    have xy : M i j ≠ 0 := by rw [hij, if_pos hp]; exact one_ne_zero
    have yx : M j i ≠ 0 := by rw [hji, if_pos hp]; exact one_ne_zero
    exact ⟨⟨⟨j, xy⟩, ⟨j, yx⟩⟩, ⟨⟨i, yx⟩, ⟨i, xy⟩⟩⟩
  · intro h
    by_contra hp
    exact (nonzero_intersection M hr h.1.1 h.2.2) (by simpa [hp] using hij)

def Fits (G : SimpleGraph ι) [DecidableRel G.Adj]
    (bad : ι → ι → Prop) (M : Matrix ι ι K) : Prop :=
  ∀ i j, i ≠ j → ¬ bad i j → M i j = if G.Adj i j then 1 else 0

/-- For any symmetric set of allowed unordered errors, feasibility at rank one
over any field is equivalent to editing the graph to a clique and isolates. -/
theorem fits_iff_clique (G : SimpleGraph ι) [DecidableRel G.Adj]
    (bad : ι → ι → Prop) (symmetric : ∀ i j, bad i j → bad j i) :
    (∃ M : Matrix ι ι K, M.rank ≤ 1 ∧ Fits G bad M) ↔
    ∃ S : ι → Prop, ∀ i j, i ≠ j → ¬ bad i j → (G.Adj i j ↔ S i ∧ S j) := by
  classical
  constructor
  · rintro ⟨M, hr, fit⟩
    refine ⟨active M, ?_⟩
    intro i j hne hb
    have reverse : M j i = if G.Adj i j then 1 else 0 := by
      have h := fit j i hne.symm (fun h => hb (symmetric j i h))
      by_cases a : G.Adj i j
      · simpa [a, G.symm a] using h
      · have rev : ¬ G.Adj j i := fun e => a (G.symm e)
        simpa [a, rev] using h
    exact rounded_pair M hr i j (G.Adj i j) (fit i j hne hb) reverse
  · rintro ⟨S, agree⟩
    refine ⟨cliqueMatrix S, clique_rank S, ?_⟩
    intro i j hne hb
    by_cases h : G.Adj i j
    · simp [cliqueMatrix, h, (agree i j hne hb).mp h]
    · have hh : ¬ (S i ∧ S j) := fun hs => h ((agree i j hne hb).mpr hs)
      simp [cliqueMatrix, h, hh]

end RankOneEditing

#print axioms RankOneEditing.nonzero_intersection
#print axioms RankOneEditing.clique_rank
#print axioms RankOneEditing.rounded_pair
#print axioms RankOneEditing.fits_iff_clique
