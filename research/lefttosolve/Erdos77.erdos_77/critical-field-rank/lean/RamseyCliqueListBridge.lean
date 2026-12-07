module
public import RamseyCriticalRankScale
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Pairwise

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77Universality Erdos77FactorRigidity

theorem cliqueFree_avoids_lists {V : Type} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (S : List V) (c : Bool) (T : List V)
    (h : Mono (fun x y => decide (G.Adj x y)) c S T) : T.length<k := by
  classical
  let : Std.Symm G.Adj := G.symm
  let : Std.Symm Gᶜ.Adj := Gᶜ.symm
  apply Nat.lt_of_not_ge
  intro large
  have card := List.toFinset_card_of_nodup h.distinct
  cases c with
  | true =>
    have pairs : T.Pairwise G.Adj := h.pairs.imp (fun e => of_decide_eq_true e)
    exact (red.mono large) T.toFinset
      ⟨(List.pairwise_iff_coe_toFinset_pairwise h.distinct).mpr pairs,card⟩
  | false =>
    have nonedges : T.Pairwise (fun x y => ¬G.Adj x y) :=
      h.pairs.imp (fun e => of_decide_eq_false e)
    have pairs : T.Pairwise Gᶜ.Adj := h.distinct.and nonedges
    exact (blue.mono large) T.toFinset
      ⟨(List.pairwise_iff_coe_toFinset_pairwise h.distinct).mpr pairs,card⟩

theorem cliqueFree_host_forces_width {V K : Type} [Fintype V] [Lean.Grind.Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k t r : ℕ) (hk : 0<k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (size : k*2^t≤Fintype.card V)
    (M : V → V → K) (rank : FactorRankAtMost r M)
    (fit : ∀ x y, x≠y → M x y=if G.Adj x y then 1 else 0) : t<r := by
  classical
  let S := (Finset.univ : Finset V).toList
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) :=
    fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  apply avoiding_host_forces_width (fun x y => decide (G.Adj x y)) sym M r k t hk rank S
    (Finset.nodup_toList _)
  · simpa only [S,Finset.length_toList,Finset.card_univ] using size
  · exact cliqueFree_avoids_lists G red blue S
  · intro x _ y _ ne
    simpa only [decide_eq_true_eq] using fit x y ne

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.cliqueFree_avoids_lists
#print axioms Erdos77CriticalFieldRank.cliqueFree_host_forces_width
