import PlaneStep
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace OrdinalRay

universe u

open SimpleGraph

/-- The vertices already selected, the labels promised infinitely many further
visits, and the admissible vertices for the next finite round. -/
structure PlaneState {J : Type u} (G : SimpleGraph (J × ℕ)) where
  chosen : Finset (J × ℕ)
  active : Finset J
  rest : Set (J × ℕ)
  ind : G.IsIndepSet (chosen : Set (J × ℕ))
  safe : ∀ x ∈ rest, x ∉ chosen ∧ ∀ y ∈ chosen, ¬ G.Adj y x
  many : (liveColumns rest).Infinite
  live : ∀ j ∈ active, j ∈ liveColumns rest

theorem plane_pick {J : Type u} (G : SimpleGraph (J × ℕ)) (hr : ¬ HasRay G)
    (s : PlaneState G) (j : J) (hj : j ∈ s.active) :
    ∃ t : PlaneState G, t.active = s.active ∧ s.chosen ⊆ t.chosen ∧
      ∃ x ∈ t.chosen, x ∉ s.chosen ∧ x.1 = j := by
  classical
  obtain ⟨x,hx,col,many,live⟩ := choose_in_live_column G hr s.rest s.many s.active s.live j hj
  have fresh := (s.safe x hx).1
  have apart := (s.safe x hx).2
  let next : PlaneState G :=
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
        obtain ⟨old,ne,free⟩ := hy
        obtain ⟨notold,past⟩ := s.safe y old
        refine ⟨fun h => (Finset.mem_insert.mp h).elim ne notold, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | prior
        · exact free
        · exact past z prior
      many := many
      live := live }
  exact ⟨next,rfl,Finset.subset_insert _ _,x,Finset.mem_insert_self _ _,fresh,col⟩

/-- A finite round visits all promised columns and selects a distinct new
vertex in each of them while the reservoirs remain positive. -/
theorem plane_sweep {J : Type u} (G : SimpleGraph (J × ℕ)) (hr : ¬ HasRay G)
    (s : PlaneState G) (F : Finset J) (included : F ⊆ s.active) :
    ∃ t : PlaneState G, t.active = s.active ∧ s.chosen ⊆ t.chosen ∧
      ∀ j ∈ F, ∃ x ∈ t.chosen, x ∉ s.chosen ∧ x.1 = j := by
  classical
  induction F using Finset.induction_on generalizing s with
  | empty => exact ⟨s,rfl,fun _ h => h,by simp⟩
  | @insert j F _ ih =>
    obtain ⟨mid, same, enlarges, covered⟩ := ih s
      (fun i hi => included (Finset.mem_insert_of_mem hi))
    have visit : j ∈ mid.active := by
      rw [same]
      exact included (Finset.mem_insert_self _ _)
    obtain ⟨t, same', enlarges', x, hx, fresh, col⟩ := plane_pick G hr mid j visit
    refine ⟨t, same'.trans same, fun _ h => enlarges' (enlarges h), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨x, hx, fun old => fresh (enlarges old), col⟩
    · obtain ⟨y,hy,newy,cy⟩ := covered i hi
      exact ⟨y,enlarges' hy,newy,cy⟩

/-- A completed round adds a fresh label and increases the selected subset in
every previously active column. -/
theorem plane_round {J : Type u} (G : SimpleGraph (J × ℕ)) (hr : ¬ HasRay G)
    (s : PlaneState G) :
    ∃ t : PlaneState G, s.active ⊆ t.active ∧ s.chosen ⊆ t.chosen ∧
      (∃ j ∈ t.active, j ∉ s.active) ∧
      ∀ j ∈ s.active, ∃ x ∈ t.chosen, x ∉ s.chosen ∧ x.1 = j := by
  classical
  obtain ⟨j,good,newj⟩ := s.many.exists_notMem_finset s.active
  let more : PlaneState G := { s with
    active := insert j s.active
    live := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact good
      · exact s.live i h }
  obtain ⟨t,same,enlarges,hit⟩ := plane_sweep G hr more more.active (fun _ h => h)
  refine ⟨t, ?_, enlarges, ⟨j,?_,newj⟩, ?_⟩
  · intro i hi
    rw [same]
    exact Finset.mem_insert_of_mem hi
  · rw [same]
    exact Finset.mem_insert_self _ _
  · intro i hi
    exact hit i (Finset.mem_insert_of_mem hi)

end OrdinalRay

#print axioms OrdinalRay.plane_pick
#print axioms OrdinalRay.plane_sweep
#print axioms OrdinalRay.plane_round
