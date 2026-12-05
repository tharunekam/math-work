import TriangleIntersection

namespace Erdos64C8

open SimpleGraph Finset

/-- A chain of original three-cliques. At each step the new triangle meets
the rest of the chain only at the junction. The final index records the union
of its vertices and also contains the endpoint of an empty chain. -/
inductive TriangleStrip {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ℕ → V → V → Finset V → Prop
  | nil (v : V) : TriangleStrip G 0 v v {v}
  | step {n : ℕ} {u v w : V} {used : Finset V} (t : TriangleNode G)
      (us : u ∈ t.val) (vs : v ∈ t.val) (uv : u ≠ v)
      (joins : ∀ x ∈ t.val, x ∈ used → x = v) (tail : TriangleStrip G n v w used) :
      TriangleStrip G (n + 1) u w (t.val ∪ used)

/-- The full detour path in such a chain is simple and lies in its recorded
support. This supplies the distinctness needed to select any number of detours. -/
theorem TriangleStrip.expand {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {u w : V} {used : Finset V} (chain : TriangleStrip G n u w used) :
    ∃ full, TrianglePath G.Adj n u w full ∧ full.Nodup ∧ ∀ x ∈ full, x ∈ used := by
  induction chain with
  | nil v =>
    exact ⟨[v], .nil v, by simp, by simp⟩
  | @step n u v w used t us vs uv joins tail ih =>
    obtain ⟨full, route, nodup, inside⟩ := ih
    obtain ⟨via, memVia, viaNeU, viaNeV, fullRoute⟩ := prepend_triangle us vs uv route
    have uOut : u ∉ full := fun h => uv (joins u us (inside u h))
    have viaOut : via ∉ full := fun h => viaNeV (joins via memVia (inside via h))
    refine ⟨u :: via :: full, fullRoute, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [viaNeU.symm, uOut], List.nodup_cons.mpr ⟨viaOut, nodup⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Finset.mem_union_left _ us
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Finset.mem_union_left _ memVia
      · exact Finset.mem_union_right _ (inside x hx)

/-- An edge cannot close a strip of two to seven triangles when both forbidden
cycle lengths are absent. This includes the open part of a chordless ring. -/
theorem TriangleStrip.no_short_closure {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {u w : V} {used : Finset V} (chain : TriangleStrip G n u w used)
    (lo : 2 ≤ n) (hi : n ≤ 7) (noFour : ¬ cycleGraph 4 ⊑ G)
    (noEight : ¬ cycleGraph 8 ⊑ G) : ¬ G.Adj w u := by
  obtain ⟨_, route, nodup, _⟩ := chain.expand
  exact route.no_short_closure nodup lo hi noFour noEight

end Erdos64C8
