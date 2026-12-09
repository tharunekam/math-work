import AdaptivePathGame
import PruningRealization

/-! At the first limit a single winning start can have no reply which works for every finite horizon. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

theorem omega_layer_iff_all_finite_games {V : Type} (κ : Cardinal) (N : V → Set V) (v : V) :
    v ∈ layer κ N Set.univ ω ↔ ∀ n : ℕ, wins κ N n v := by
  constructor
  · intro survive n
    exact (wins_iff_layer κ N n v).mpr
      (antitone_layer κ N Set.univ (Ordinal.natCast_lt_omega0 n).le survive)
  · intro play
    rw [limit_layer κ N Set.univ Ordinal.isSuccLimit_omega0, Set.mem_iInter]
    intro b
    obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp b.property
    rw [eq]
    exact (wins_iff_layer κ N n v).mp (play n)

/-- At every infinite threshold there is a rayless graph with a common
winning root for every finite game. For each n there are at least κ first
moves winning n further rounds, but each individual first move loses at
some finite horizon, even if the first forbidden set is empty. -/
theorem unbounded_finite_games_have_no_uniform_reply (κ : Cardinal) (infinite : ℵ₀ ≤ κ) :
    ∃ (V : Type) (G : SimpleGraph V) (v : V),
      ¬ OrdinalRay.HasRay G ∧ (∀ n : ℕ, wins κ G.neighborSet n v) ∧
      (∀ n : ℕ, κ ≤ #(G.neighborSet v ∩ {w | wins κ G.neighborSet n w} : Set V)) ∧
      ∀ w ∈ G.neighborSet v, ∃ n : ℕ, ¬ wins κ G.neighborSet n w := by
  classical
  let δ : Ordinal := ω + 1
  let rel : δ.ToType → δ.ToType → Prop := (· < ·)
  let r := Ordinal.typein rel
  have total : Ordinal.type rel = δ := Ordinal.type_toType δ
  have below (j : δ.ToType) : r j < δ := (Ordinal.typein_lt_type rel j).trans_eq total
  have onto (a : Ordinal) (ha : a < δ) : ∃ j, r j = a :=
    Ordinal.typein_surj rel (ha.trans_eq total.symm)
  obtain ⟨root,topRank⟩ := onto ω (lt_add_one _)
  have fills (j : δ.ToType) (a : Ordinal) (ha : a < r j) := onto a (ha.trans (below j))
  let V := List (δ.ToType × κ.out)
  let G : SimpleGraph V := word_graph r root
  let v : V := []
  have exactRank (i : Ordinal) (w : V) :
      w ∈ layer κ G.neighborSet Set.univ i ↔ i ≤ r (label root w) := by
    change w ∈ layer κ (wordNeighbors r root) Set.univ i ↔ _
    rw [word_profile κ infinite κ.mk_out.ge r root fills i] <;> rfl
  have survives (n : ℕ) : wins κ G.neighborSet n v := by
    apply (wins_iff_layer κ G.neighborSet n v).mpr
    apply (exactRank _ _).mpr
    change (n : Ordinal) ≤ r root
    rw [topRank]
    exact (Ordinal.natCast_lt_omega0 n).le
  refine ⟨V,G,v,word_rayless r root,survives,?_,?_⟩
  · intro n
    apply (large_iff_escapes _).mpr
    intro B small
    obtain ⟨w,edge,clear,tail⟩ := survives (n+1) B small
    exact ⟨w,⟨edge,tail⟩,clear⟩
  · intro w hw
    change child r root [] w ∨ child r root w [] at hw
    rcases hw with down | up
    · have lower := child_rank down
      change r (label root w) < r root at lower
      rw [topRank] at lower
      obtain ⟨n,rank⟩ := Ordinal.lt_omega0.mp lower
      refine ⟨n+1,?_⟩
      intro play
      have imp := (exactRank _ _).mp ((wins_iff_layer κ G.neighborSet (n+1) w).mp play)
      rw [rank,Nat.cast_succ] at imp
      exact (lt_add_one (n : Ordinal)).not_ge imp
    · have bad := child_length up
      simp at bad

end DegreePruning

#print axioms DegreePruning.omega_layer_iff_all_finite_games
#print axioms DegreePruning.unbounded_finite_games_have_no_uniform_reply
