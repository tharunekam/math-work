import AdaptivePathGameCore
import FiniteNeighbors

/-! Pruning ranks under arbitrary edits to the edges incident to one vertex. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

/-- Keep precisely the chosen neighbors of the root and retain all other edges. -/
def thinAtRoot (G : SimpleGraph V) (r : V) (keep : Set V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ (v = r → w ∈ keep) ∧ (w = r → v ∈ keep)
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

theorem thinAtRoot_neighbors (G : SimpleGraph V) (r : V) (keep : Set V) :
    (thinAtRoot G r keep).neighborSet r = G.neighborSet r ∩ keep := by
  ext w
  change (G.Adj r w ∧ (r = r → w ∈ keep) ∧ (w = r → r ∈ keep)) ↔
    G.Adj r w ∧ w ∈ keep
  constructor
  · exact fun h => ⟨h.1,h.2.1 rfl⟩
  · rintro ⟨edge,selected⟩
    exact ⟨edge,fun _ => selected,fun eq => eq ▸ selected⟩

theorem thinAtRoot_rayless (G : SimpleGraph V) (r : V) (keep : Set V)
    (rayless : ¬ OrdinalRay.HasRay G) : ¬ OrdinalRay.HasRay (thinAtRoot G r keep) := by
  rintro ⟨f,inj,walk⟩
  exact rayless ⟨f,inj,fun n => (walk n).1⟩

/-- Deleting any number of edges at one root preserves every ordinal pruning
layer away from the root, even at singular infinite thresholds. -/
theorem thinAtRoot_layer_off_root {κ : Cardinal} (inf : ℵ₀ ≤ κ) (G : SimpleGraph V)
    (r : V) (keep A : Set V) (a : Ordinal) {v : V} (off : v ≠ r) :
    v ∈ layer κ (thinAtRoot G r keep).neighborSet A a ↔ v ∈ layer κ G.neighborSet A a := by
  apply agree_all_stages inf (thinAtRoot G r keep).neighborSet G.neighborSet A A
    {w | w ≠ r} (fun _ => {r}) (fun _ _ => Iff.rfl) _ _ a v off
  · intro w _
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le inf
  · intro x hx y hy _
    have xne : x ≠ r := hx
    have yne : y ≠ r := by simpa only [Set.mem_singleton_iff] using hy
    refine ⟨yne,fun e => e.1,fun e => ⟨e,fun h => (xne h).elim,fun h => (yne h).elim⟩⟩

theorem thinAtRoot_wins_off_root {κ : Cardinal} (inf : ℵ₀ ≤ κ) (G : SimpleGraph V)
    (r : V) (keep : Set V) (n : ℕ) {v : V} (off : v ≠ r) :
    wins κ (thinAtRoot G r keep).neighborSet n v ↔ wins κ G.neighborSet n v := by
  exact (wins_iff_layer κ (thinAtRoot G r keep).neighborSet n v).trans
    ((thinAtRoot_layer_off_root inf G r keep Set.univ (n : Ordinal) off).trans
      (wins_iff_layer κ G.neighborSet n v).symm)

/-- A root wins the next finite game precisely when the chosen original
neighbors that can win the remaining rounds have cardinality at least κ. -/
theorem thinAtRoot_wins_succ {κ : Cardinal} (inf : ℵ₀ ≤ κ) (G : SimpleGraph V)
    (r : V) (keep : Set V) (n : ℕ) :
    wins κ (thinAtRoot G r keep).neighborSet (n+1) r ↔
      κ ≤ #((G.neighborSet r ∩ keep) ∩ {w | wins κ G.neighborSet n w} : Set V) := by
  let S := (G.neighborSet r ∩ keep) ∩ {w | wins κ G.neighborSet n w}
  change _ ↔ κ ≤ #S
  rw [large_iff_escapes]
  constructor
  · intro play B small
    obtain ⟨w,edge,fresh,survives⟩ := play B small
    rw [thinAtRoot_neighbors] at edge
    have off : w ≠ r := fun eq => G.loopless.irrefl r (eq ▸ edge.1)
    exact ⟨w,⟨edge,(thinAtRoot_wins_off_root inf G r keep n off).mp survives⟩,fresh⟩
  · intro escape B small
    obtain ⟨w,⟨edge,survives⟩,fresh⟩ := escape B small
    have off : w ≠ r := fun eq => G.loopless.irrefl r (eq ▸ edge.1)
    refine ⟨w,?_,fresh,(thinAtRoot_wins_off_root inf G r keep n off).mpr survives⟩
    rw [thinAtRoot_neighbors]
    exact edge

end DegreePruning

#print axioms DegreePruning.thinAtRoot_layer_off_root
#print axioms DegreePruning.thinAtRoot_wins_succ
