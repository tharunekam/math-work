import ResidualCases

namespace Green17Bridge

/-- A local exclusion says that a model of the original formula cannot match this cube. -/
def ExcludesCube (F : CNF Nat) (cube : List (Literal Nat)) : Prop :=
  ∀ f, F.eval f = true → MatchesCube f cube → False

theorem matchesCube_cons (f : Nat → Bool) (v : Nat) (b : Bool) (cube : List (Literal Nat))
    (hv : f v = b) (h : MatchesCube f cube) : MatchesCube f ((v, b) :: cube) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | ht
  · exact hv
  · exact h p ht

/-- Exhaustive binary splitting eliminates a parent as soon as both children close. -/
theorem excludesCube_split (F : CNF Nat) (cube : List (Literal Nat)) (v : Nat)
    (red : ExcludesCube F ((v, true) :: cube)) (blue : ExcludesCube F ((v, false) :: cube)) :
    ExcludesCube F cube := by
  intro f hs hm
  cases hv : f v with
  | false => exact blue f hs (matchesCube_cons f v false cube hv hm)
  | true => exact red f hs (matchesCube_cons f v true cube hv hm)

inductive CaseTree where
  | leaf
  | split (v : Nat) (whenTrue whenFalse : CaseTree) 
deriving Inhabited

/-- Cube lists use newest assumptions first so each Boolean split is a list constructor. -/
def CaseTree.guards : CaseTree → List (Literal Nat) → List (List (Literal Nat))
  | .leaf, cube => [cube]
  | .split v t e, cube => t.guards ((v,true) :: cube) ++ e.guards ((v,false) :: cube)

theorem CaseTree.excludes_of_leaves (F : CNF Nat) (tree : CaseTree) (cube : List (Literal Nat))
    (hc : ∀ guard ∈ tree.guards cube, ExcludesCube F guard) : ExcludesCube F cube := by
  induction tree generalizing cube with
  | leaf => exact hc cube (by simp [guards])
  | split v t e iht ihe =>
    apply excludesCube_split F cube v
    · apply iht
      intro guard hg
      exact hc guard (List.mem_append_left _ hg)
    · apply ihe
      intro guard hg
      exact hc guard (List.mem_append_right _ hg)

end Green17Bridge

#print axioms Green17Bridge.CaseTree.excludes_of_leaves
