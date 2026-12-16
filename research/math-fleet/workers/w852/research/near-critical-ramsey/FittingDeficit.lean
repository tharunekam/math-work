import RamseyGluing
import RamseyHollowRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RamseyGluing

open SimpleGraph Erdos77DiagonalExtension

variable {F V : Type*} [Field F] [Fintype V] [DecidableEq V]

private theorem zero_diagonal_clique (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix V V F) (r : ℕ) (rankBound : M.rank ≤ r)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0)
    (S : Finset V) (zero : ∀ x ∈ S, M x x = 0) (clique : G.IsClique (S : Set V)) :
    S.card ≤ r + 1 ∧ ((r : F) ≠ 0 → S.card ≤ r) := by
  classical
  have block : M.submatrix (fun i : S => i.val) (fun i : S => i.val) =
      (hollow : Matrix S S F) := by
    ext i j
    by_cases same : i = j
    · subst j
      simpa [hollow, Matrix.submatrix_apply, Matrix.one_apply] using zero i.val i.property
    · have ne : i.val ≠ j.val := fun h => same (Subtype.ext h)
      have adj := clique i.property j.property ne
      simpa [hollow, Matrix.submatrix_apply, Matrix.one_apply, same, adj] using fit i.val j.val ne
  have small := (M.rank_submatrix_le (fun i : S => i.val) (fun i : S => i.val)).trans rankBound
  rw [block] at small
  have size : S.card ≤ r + 1 := by
    have first := hollow_rank_add_one (F := F) (ι := S)
    simp only [Fintype.card_coe] at first
    omega
  refine ⟨size, ?_⟩
  intro positive
  by_contra large
  have exactSize : Fintype.card ↥S = r+1 := by
    simp only [Fintype.card_coe]
    omega
  have regular : (Fintype.card ↥S : F) - 1 ≠ 0 := by simpa [exactSize] using positive
  rw [hollow_rank_full regular, exactSize] at small
  omega

private theorem nonzero_diagonal_independent (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix V V F) (r : ℕ) (rankBound : M.rank ≤ r)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0)
    (S : Finset V) (nonzero : ∀ x ∈ S, M x x ≠ 0) (clique : Gᶜ.IsClique (S : Set V)) :
    S.card ≤ r := by
  classical
  let d (v : S) : F := M v.val v.val
  have block : M.submatrix (fun i : S => i.val) (fun i : S => i.val) = Matrix.diagonal d := by
    ext i j
    by_cases same : i = j
    · subst j
      simp [d]
    · have ne : i.val ≠ j.val := fun h => same (Subtype.ext h)
      have nonedge := (clique i.property j.property ne).2
      simpa [Matrix.submatrix_apply, Matrix.diagonal_apply, same, nonedge] using fit i.val j.val ne
  have full : (Matrix.diagonal d).rank = Fintype.card ↥S := Matrix.rank_of_det_ne_zero (by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i.val i.property))
  have small := (M.rank_submatrix_le (fun i : S => i.val) (fun i : S => i.val)).trans rankBound
  simpa only [block, full, Fintype.card_coe] using small

/-- A rank bound for any fitting matrix gives an order deficit at the registered
off-diagonal Ramsey number. The stronger bound holds when r is nonzero in the field. -/
theorem fitting_order_deficit (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t r : ℕ) (red : G.CliqueFree s) (blue : Gᶜ.CliqueFree t)
    (M : Matrix V V F) (rankBound : M.rank ≤ r)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0) :
    Fintype.card V + classicalRamsey (s-(r+1)) (t-r) ≤ classicalRamsey s t ∧
    ((r : F) ≠ 0 →
      Fintype.card V + classicalRamsey (s-r) (t-r) ≤ classicalRamsey s t) := by
  classical
  let A : Set V := {v | M v v = 0}
  have ca (S : Finset V) (hs : (S : Set V) ⊆ A) (cl : G.IsClique (S : Set V)) :
      S.card ≤ r+1 ∧ ((r : F) ≠ 0 → S.card ≤ r) :=
    zero_diagonal_clique G M r rankBound fit S (fun v hv => hs hv) cl
  have cb (S : Finset V) (hs : (S : Set V) ⊆ Aᶜ) (cl : Gᶜ.IsClique (S : Set V)) :
      S.card ≤ r :=
    nonzero_diagonal_independent G M r rankBound fit S (fun v hv => hs hv) cl
  exact ⟨order_add_residual_ramsey_le G A s t (r+1) r red blue
      (fun S hs cl => (ca S hs cl).1) cb,
    fun positive => order_add_residual_ramsey_le G A s t r r red blue
      (fun S hs cl => (ca S hs cl).2 positive) cb⟩

/-- In a critical graph, deleting vertices to fix all off-diagonal matrix errors
costs at least the residual Ramsey number minus one. S lists the retained vertices. -/
theorem fitting_error_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t r : ℕ) (red : G.CliqueFree s) (blue : Gᶜ.CliqueFree t)
    (critical : Fintype.card V + 1 = classicalRamsey s t)
    (M : Matrix V V F) (rankBound : M.rank ≤ r) (S : Finset V)
    (fit : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M x y = if G.Adj x y then 1 else 0) :
    classicalRamsey (s-(r+1)) (t-r) - 1 ≤ Fintype.card V - S.card ∧
    ((r : F) ≠ 0 → classicalRamsey (s-r) (t-r) - 1 ≤ Fintype.card V - S.card) := by
  classical
  let H := G.induce (S : Set V)
  let emb : H ↪g G := SimpleGraph.Embedding.induce (S : Set V)
  have hr : H.CliqueFree s := SimpleGraph.CliqueFree.anti_isContained ⟨emb.toCopy⟩ red
  have hb : Hᶜ.CliqueFree t := SimpleGraph.CliqueFree.anti_isContained
    ⟨(SimpleGraph.Embedding.complEquiv emb).toCopy⟩ blue
  let K := M.submatrix (fun i : S => i.val) (fun i : S => i.val)
  have kr : K.rank ≤ r := (M.rank_submatrix_le _ _).trans rankBound
  have fk : ∀ x y : S, x ≠ y → K x y = if H.Adj x y then 1 else 0 := by
    intro x y ne
    have entry := fit x.val x.property y.val y.property (fun eq => ne (Subtype.ext eq))
    change M x.val y.val = _
    by_cases adj : H.Adj x y
    · have oldAdj : G.Adj x.val y.val := adj
      rw [if_pos adj]
      simpa only [if_pos oldAdj] using entry
    · have oldNonedge : ¬ G.Adj x.val y.val := adj
      rw [if_neg adj]
      simpa only [if_neg oldNonedge] using entry
  obtain ⟨weak, strong⟩ := fitting_order_deficit H s t r hr hb K kr fk
  have vc : Fintype.card ↥S = S.card := by simp
  rw [vc] at weak strong
  have subsetSize : S.card ≤ Fintype.card V := Finset.card_le_univ S
  constructor
  · omega
  · intro positive
    have h := strong positive
    omega

#print axioms fitting_order_deficit
#print axioms fitting_error_cover

end RamseyGluing
