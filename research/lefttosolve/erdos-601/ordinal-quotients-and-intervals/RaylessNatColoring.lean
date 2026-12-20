import RaylessColorComponents
import Ray

namespace OrdinalRay

open SimpleGraph Set

/-- A connected, non-countably-colorable region with a designated endpoint. -/
private structure ColorRegion {V : Type} (G : SimpleGraph V) where
  carrier : Set V
  root : V
  mem : root ∈ carrier
  cuts : ConnectedCutsOn G carrier
  bad : ¬ NatColorableOn G carrier

private theorem nextColorRegion {V : Type} (G : SimpleGraph V) (s : ColorRegion G) :
    ∃ t : ColorRegion G, t.carrier ⊆ s.carrier ∧ s.root ∉ t.carrier ∧ G.Adj s.root t.root := by
  classical
  let U := s.carrier \ {s.root}
  have bad : ¬ NatColorableOn G U := fun good => s.bad (natColorableOn_of_delete G _ _ good)
  obtain ⟨T,sub,nonempty,connected,stillBad,closed⟩ := bad_component_of_not_natColorable G U bad
  have subS : T ⊆ s.carrier := fun x hx => (sub hx).1
  have outside : s.root ∉ T := fun h => (sub h).2 rfl
  obtain ⟨y,hy,z,⟨hz,zo⟩,edge⟩ := s.cuts T subS nonempty ⟨s.root,s.mem,outside⟩
  have eq : z = s.root := by
    by_contra ne
    exact zo (closed y hy z ⟨hz,ne⟩ edge)
  exact ⟨⟨T,y,hy,connected,stillBad⟩,subS,outside,eq ▸ edge.symm⟩

/-- An uncountably chromatic graph contains a one-way infinite simple
path. Successively remove the current endpoint and move to an adjacent
component that is still uncountably chromatic. -/
theorem hasRay_of_not_natColorable {V : Type} (G : SimpleGraph V)
    (bad : ¬ NatColorableOn G Set.univ) : HasRay G := by
  classical
  obtain ⟨S,_,⟨r,hr⟩,connected,regionBad,_⟩ := bad_component_of_not_natColorable G Set.univ bad
  let initial : ColorRegion G := ⟨S,r,hr,connected,regionBad⟩
  let next (s : ColorRegion G) := (nextColorRegion G s).choose
  let seq : ℕ → ColorRegion G := fun n => next^[n] initial
  have succ (n : ℕ) : seq (n+1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have step (n : ℕ) : (seq (n+1)).carrier ⊆ (seq n).carrier ∧
      (seq n).root ∉ (seq (n+1)).carrier ∧ G.Adj (seq n).root (seq (n+1)).root := by
    rw [succ]
    exact (nextColorRegion G (seq n)).choose_spec
  have nested : Antitone (fun n => (seq n).carrier) := antitone_nat_of_succ_le (fun n => (step n).1)
  have distinct (m n : ℕ) (lt : m < n) : (seq m).root ≠ (seq n).root := by
    intro eq
    apply (step m).2.1
    rw [eq]
    exact nested (show m+1 ≤ n from lt) (seq n).mem
  refine ⟨fun n => (seq n).root,?_,fun n => (step n).2.2⟩
  intro m n eq
  exact le_antisymm (le_of_not_gt (fun gt => distinct n m gt eq.symm))
    (le_of_not_gt (fun lt => distinct m n lt eq))

/-- Every rayless graph on a carrier of any cardinality admits a proper
coloring by natural numbers. -/
theorem natColoring_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    Nonempty (G.Coloring ℕ) := by
  classical
  have good : NatColorableOn G Set.univ := by
    by_contra bad
    exact rayless (hasRay_of_not_natColorable G bad)
  obtain ⟨color,proper⟩ := good
  exact ⟨SimpleGraph.Coloring.mk color (fun {x y} e => proper x trivial y trivial e)⟩

end OrdinalRay

#print axioms OrdinalRay.hasRay_of_not_natColorable
#print axioms OrdinalRay.natColoring_of_rayless
