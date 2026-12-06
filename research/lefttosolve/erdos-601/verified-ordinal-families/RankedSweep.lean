import RankedRequests
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace OrdinalRay.RankedRequests

open SimpleGraph

universe u v
variable {V : Type u} {I : Type v} {D : RankedRequests V I} {G : SimpleGraph V}

/-- The remaining vertices still meet every active positive requirement. -/
structure Stage (D : RankedRequests V I) (G : SimpleGraph V) where
  chosen : Finset V
  active : Finset I
  rest : Set V
  ind : G.IsIndepSet (chosen : Set V)
  safe : ∀ x ∈ rest, x ∉ chosen ∧ ∀ y ∈ chosen, ¬ G.Adj y x
  live : ∀ i ∈ active, D.positive i rest

/-- During one visit a terminal task gains a selected vertex, or a branching
task gains a previously inactive child. -/
def served (s t : Stage D G) (i : I) : Prop :=
  (D.leaf i → ∃ x ∈ t.chosen, x ∉ s.chosen ∧ x ∈ D.region i) ∧
  (¬ D.leaf i → ∃ n, D.child i n ∈ t.active ∧ D.child i n ∉ s.active)

theorem served_between {s a b t : Stage D G} {i : I}
    (sca : s.chosen ⊆ a.chosen) (saa : s.active ⊆ a.active)
    (bct : b.chosen ⊆ t.chosen) (bat : b.active ⊆ t.active)
    (h : served a b i) : served s t i := by
  constructor
  · intro leaf
    obtain ⟨x, picked, fresh, inside⟩ := h.1 leaf
    exact ⟨x, bct picked, fun old => fresh (sca old), inside⟩
  · intro internal
    obtain ⟨n, activated, fresh⟩ := h.2 internal
    exact ⟨n, bat activated, fun old => fresh (saa old)⟩

theorem visit (hr : ¬ HasRay G) (s : Stage D G) (i : I) (hi : i ∈ s.active) :
    ∃ t : Stage D G, s.chosen ⊆ t.chosen ∧ s.active ⊆ t.active ∧ served s t i := by
  classical
  by_cases leaf : D.leaf i
  · obtain ⟨x, hx, keep⟩ := D.pick_leaf G hr s.rest s.active s.live i hi leaf
    obtain ⟨fresh, apart⟩ := s.safe x hx.1
    let t : Stage D G :=
      { chosen := insert x s.chosen
        active := s.active
        rest := residualAfter G x s.rest
        ind := by
          apply (isIndepSet_iff G).2
          intro a ha b hb ne edge
          change a ∈ insert x s.chosen at ha
          change b ∈ insert x s.chosen at hb
          rcases Finset.mem_insert.mp ha with ax | olda
          · subst a
            rcases Finset.mem_insert.mp hb with bx | oldb
            · exact ne bx.symm
            · exact apart b oldb edge.symm
          · rcases Finset.mem_insert.mp hb with bx | oldb
            · subst b
              exact apart a olda edge
            · exact s.ind olda oldb ne edge
        safe := by
          intro y hy
          obtain ⟨old, ne, free⟩ := hy
          obtain ⟨notold, past⟩ := s.safe y old
          refine ⟨fun h => (Finset.mem_insert.mp h).elim ne notold, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with zx | prior
          · simpa only [zx] using free
          · exact past z prior
        live := keep }
    refine ⟨t, Finset.subset_insert _ _, fun _ h => h, ?_, ?_⟩
    · exact fun _ => ⟨x, Finset.mem_insert_self _ _, fresh, hx.2⟩
    · exact fun h => (h leaf).elim
  · obtain ⟨n, fresh, live⟩ := D.open_child s.rest s.active i (s.live i hi) leaf
    let t : Stage D G :=
      { s with
        active := insert (D.child i n) s.active
        live := by
          intro j hj
          rcases Finset.mem_insert.mp hj with eq | old
          · simpa only [eq] using live
          · exact s.live j old }
    refine ⟨t, fun _ h => h, Finset.subset_insert _ _, ?_, ?_⟩
    · exact fun h => (leaf h).elim
    · exact fun _ => ⟨n, Finset.mem_insert_self _ _, fresh⟩

/-- Sweep the entire starting roster. Newly opened children first need service
in the following round. -/
theorem sweep (hr : ¬ HasRay G) (s : Stage D G) (F : Finset I) (incl : F ⊆ s.active) :
    ∃ t : Stage D G, s.chosen ⊆ t.chosen ∧ s.active ⊆ t.active ∧
      ∀ i ∈ F, served s t i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨s, fun _ h => h, fun _ h => h, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨m, scm, sam, done⟩ := ih (fun _ h => incl (Finset.mem_insert_of_mem h))
    obtain ⟨t, mct, mat, now⟩ := visit hr m i (sam (incl (Finset.mem_insert_self _ _)))
    refine ⟨t, fun _ h => mct (scm h), fun _ h => mat (sam h), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with ji | old
    · subst j
      exact served_between scm sam (fun _ h => h) (fun _ h => h) now
    · exact served_between (fun _ h => h) (fun _ h => h) mct mat (done j old)

end OrdinalRay.RankedRequests

#print axioms OrdinalRay.RankedRequests.served_between
#print axioms OrdinalRay.RankedRequests.visit
#print axioms OrdinalRay.RankedRequests.sweep
