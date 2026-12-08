import ThinAtRoot
import FiniteHorizonMultiplicity

/-! Prescribing the finite winning horizons of the neighbors of one root. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

private theorem wins_shorter (κ : Cardinal) (N : V → Set V) {v : V} {i j : ℕ}
    (le : i ≤ j) (win : wins κ N j v) : wins κ N i v :=
  (wins_iff_layer κ N i v).mpr (antitone_layer κ N Set.univ
    (by exact_mod_cast le : (i : Ordinal) ≤ (j : Ordinal)) ((wins_iff_layer κ N j v).mp win))

private theorem exact_index {κ : Cardinal} {N : V → Set V} {r w : V} {i j : ℕ}
    (x : w ∈ exactHorizonNeighbors κ N r i) (y : w ∈ exactHorizonNeighbors κ N r j) : i = j := by
  rcases lt_trichotomy i j with less | eq | greater
  · exact (x.2.2 (wins_shorter κ N (by omega : i+1 ≤ j) y.2.1)).elim
  · exact eq
  · exact (y.2.2 (wins_shorter κ N (by omega : j+1 ≤ i) x.2.1)).elim

theorem exact_horizon_after_root_thinning {κ : Cardinal} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (r : V) (keep : Set V) (n : ℕ) :
    exactHorizonNeighbors κ (thinAtRoot G r keep).neighborSet r n =
      exactHorizonNeighbors κ G.neighborSet r n ∩ keep := by
  ext w
  change (w ∈ (thinAtRoot G r keep).neighborSet r ∧ _ ∧ _) ↔ (_ ∧ w ∈ keep)
  rw [thinAtRoot_neighbors]
  constructor
  · rintro ⟨⟨adj,selected⟩,win,lose⟩
    have off : w ≠ r := fun eq => G.loopless.irrefl r (eq ▸ adj)
    exact ⟨⟨adj,(thinAtRoot_wins_off_root inf G r keep n off).mp win,
      fun later => lose ((thinAtRoot_wins_off_root inf G r keep (n+1) off).mpr later)⟩,selected⟩
  · rintro ⟨⟨adj,win,lose⟩,selected⟩
    have off : w ≠ r := fun eq => G.loopless.irrefl r (eq ▸ adj)
    exact ⟨⟨adj,selected⟩,(thinAtRoot_wins_off_root inf G r keep n off).mpr win,
      fun later => lose ((thinAtRoot_wins_off_root inf G r keep (n+1) off).mp later)⟩

/-- One may prescribe each finite lifetime independently. The root still wins
every finite horizon whenever every tail of the retained fibers has size κ or
larger. All other vertices keep their full transfinite pruning profiles. -/
theorem realize_selected_horizon_fibers {κ : Cardinal} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (r : V) (F : ℕ → Set V)
    (correct : ∀ i, F i ⊆ exactHorizonNeighbors κ G.neighborSet r i)
    (tails : ∀ n : ℕ, κ ≤ #(⋃ i : ℕ, F (n+i))) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (¬ OrdinalRay.HasRay G → ¬ OrdinalRay.HasRay H) ∧
      (∀ (A : Set V) (a : Ordinal) (w : V), w ≠ r →
        (w ∈ layer κ H.neighborSet A a ↔ w ∈ layer κ G.neighborSet A a)) ∧
      (∀ n : ℕ, wins κ H.neighborSet n r) ∧
      ∀ n : ℕ, exactHorizonNeighbors κ H.neighborSet r n = F n := by
  let keep := ⋃ i : ℕ, F i
  let H := thinAtRoot G r keep
  refine ⟨H,(by intro x y edge; exact edge.1),thinAtRoot_rayless G r keep,
    fun A a w off => thinAtRoot_layer_off_root inf G r keep A a off,?_,?_⟩
  · intro k
    cases k with
    | zero => trivial
    | succ n =>
      apply (thinAtRoot_wins_succ inf G r keep n).mpr
      apply (tails n).trans (Cardinal.mk_le_mk_of_subset ?_)
      intro w mem
      obtain ⟨i,found⟩ := Set.mem_iUnion.mp mem
      have exactWin := correct (n+i) found
      exact ⟨⟨exactWin.1,Set.mem_iUnion.mpr ⟨n+i,found⟩⟩,
        wins_shorter κ G.neighborSet (by omega : n ≤ n+i) exactWin.2.1⟩
  · intro n
    rw [show H = thinAtRoot G r keep from rfl,exact_horizon_after_root_thinning inf]
    ext w
    constructor
    · rintro ⟨actual,selected⟩
      obtain ⟨i,found⟩ := Set.mem_iUnion.mp selected
      have eq : i = n := exact_index (correct i found) actual
      exact eq ▸ found
    · intro found
      exact ⟨correct n found,Set.mem_iUnion.mpr ⟨n,found⟩⟩

end DegreePruning

#print axioms DegreePruning.exact_horizon_after_root_thinning
#print axioms DegreePruning.realize_selected_horizon_fibers
