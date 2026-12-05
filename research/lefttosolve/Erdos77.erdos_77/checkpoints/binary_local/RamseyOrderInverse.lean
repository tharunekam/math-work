import RamseyDrift
import Mathlib.Data.Nat.Find

namespace Erdos77Inverse

open Filter
open Erdos77Bounds Erdos77RamseyDrift

private theorem crossing (N : ℕ) : ∃h : ℕ,N<SimpleGraph.diagonalRamsey (h+1) :=
  ⟨N,(Nat.lt_succ_self N).trans_le (le_diagonalRamsey (N+1))⟩

/-- The minimum possible order of the largest monochromatic clique among
two-colorings of the edges of the N-vertex complete graph. -/
noncomputable def guaranteed (N : ℕ) : ℕ :=Nat.find (crossing N)

theorem next_above (N : ℕ) : N<SimpleGraph.diagonalRamsey (guaranteed N+1) :=
  Nat.find_spec (crossing N)

private theorem diagonal_zero : SimpleGraph.diagonalRamsey 0=0 :=by
  by_contra nonzero
  have bad:=Nat.pos_of_ne_zero nonzero
  obtain ⟨G,red,_⟩:=exists_ramseyFree_of_lt (n:=0) (k:=0) (l:=0) bad
  exact red ∅ (by simp)

/-- Exact order adjunction for all natural indices, including zero. -/
theorem index_le_guaranteed {k N : ℕ} : k≤guaranteed N ↔ SimpleGraph.diagonalRamsey k≤N :=by
  constructor
  · intro low
    cases k with
    | zero => simp [diagonal_zero]
    | succ k =>
      exact Nat.le_of_not_gt (Nat.find_min (crossing N) (show k<guaranteed N by omega))
  · intro low
    by_contra! bad
    exact (Nat.not_lt_of_ge low) ((next_above N).trans_le
      (diagonalRamsey_monotone (show guaranteed N+1≤k by omega)))

theorem at_guaranteed (N : ℕ) : SimpleGraph.diagonalRamsey (guaranteed N)≤N :=
  index_le_guaranteed.mp le_rfl

/-- The actual extremal graph objective, with the complement carrying
the second edge color. -/
noncomputable def graphScore {N : ℕ} (G : SimpleGraph (Fin N)) :=
  max G.cliqueNum Gᶜ.cliqueNum

theorem guaranteed_le_graphScore {N : ℕ} (G : SimpleGraph (Fin N)) :
    guaranteed N≤graphScore G :=by
  rcases clique_or_compl_of_classicalRamsey_le_card G (guaranteed N) (guaranteed N) Finset.univ
      (by simpa only [Finset.card_univ,Fintype.card_fin,SimpleGraph.diagonalRamsey] using at_guaranteed N) with
    ⟨S,_,hit⟩|⟨S,_,hit⟩
  · have h : guaranteed N≤G.cliqueNum:=by simpa only [hit.card_eq] using hit.isClique.card_le_cliqueNum
    exact h.trans (le_max_left _ _)
  · have h : guaranteed N≤Gᶜ.cliqueNum:=by simpa only [hit.card_eq] using hit.isClique.card_le_cliqueNum
    exact h.trans (le_max_right _ _)

private theorem cliqueNum_lt_of_free {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (free : G.CliqueFree t) : G.cliqueNum<t :=by
  by_contra! large
  obtain ⟨S,hit⟩:=G.exists_isNClique_cliqueNum
  exact (free.mono large) S hit

/-- Some graph realizes the exact minimum over all N-vertex graphs. -/
theorem extremal_graph (N : ℕ) : ∃G : SimpleGraph (Fin N),graphScore G=guaranteed N :=by
  obtain ⟨G,red,blue⟩:=exists_ramseyFree_of_lt (k:=guaranteed N+1) (l:=guaranteed N+1) (next_above N)
  refine ⟨G,le_antisymm ?_ (guaranteed_le_graphScore G)⟩
  exact max_le (Nat.lt_succ_iff.mp (cliqueNum_lt_of_free G red))
    (Nat.lt_succ_iff.mp (cliqueNum_lt_of_free Gᶜ blue))

/-- The inverse is literally the least value of Mathlib's two graph
clique numbers under every graph coloring at this order. -/
theorem isLeast_graphScore (N : ℕ) : IsLeast (Set.range (graphScore (N:=N))) (guaranteed N) :=by
  refine ⟨extremal_graph N,?_⟩
  rintro z ⟨G,rfl⟩
  exact guaranteed_le_graphScore G

theorem guaranteed_tendsto : Tendsto guaranteed atTop atTop :=by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (SimpleGraph.diagonalRamsey k)] with N h
  exact index_le_guaranteed.mpr h

theorem diagonal_tendsto : Tendsto SimpleGraph.diagonalRamsey atTop atTop :=by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hk.trans (le_diagonalRamsey k)

theorem diagonal_pred_tendsto : Tendsto (fun k=>SimpleGraph.diagonalRamsey k-1) atTop atTop :=by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  have rate:=le_diagonalRamsey k
  omega

end Erdos77Inverse

#print axioms Erdos77Inverse.next_above
#print axioms Erdos77Inverse.index_le_guaranteed
#print axioms Erdos77Inverse.at_guaranteed
#print axioms Erdos77Inverse.guaranteed_le_graphScore
#print axioms Erdos77Inverse.extremal_graph
#print axioms Erdos77Inverse.isLeast_graphScore
#print axioms Erdos77Inverse.guaranteed_tendsto
#print axioms Erdos77Inverse.diagonal_pred_tendsto
