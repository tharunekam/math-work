abbrev nodeTest := checkNode
abbrev successorList := genChildren

structure VerifiedCut where
  state : State
  proof : Valid state.1 state.2.1 state.2.2.1 state.2.2.2

def verifyCut (state : State) (cuts : List VerifiedCut) (tree : Cert)
    (ok : checkTree (cuts.map VerifiedCut.state) state.1 state.2.1
      state.2.2.1 state.2.2.2 tree = true) : VerifiedCut := by
  refine ⟨state, checkTree_sound (cuts := cuts.map VerifiedCut.state) ?_ tree _ _ _ _ ok⟩
  intro s hs
  obtain ⟨cut, _, rfl⟩ := List.mem_map.mp hs
  exact cut.proof

#print axioms verifyCut
end MathFleet.W114.ZeroThree
