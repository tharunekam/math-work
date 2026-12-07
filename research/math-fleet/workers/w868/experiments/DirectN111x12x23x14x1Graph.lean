import W868Draft.DirectDegreeLeaf
import W868Draft.DirectN111x12x23x14x1
import Mathlib.Data.Fin.VecNotation

namespace W868.DirectN111x12x23x14x1

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles W868.GraphLeaves Std.Sat

def profile : Profile := ((1,2,3,4),(1,2,1,1))

/- Direct edge-variable CNF SHA-256 ba46ef720ea8ffef313e1f8210720a833acbff79294517e1cfdc14587c7b6a2a.
RUP SHA-256 a0b788d568d4ebb0e1ba91193a9141e3b4d739d31167dd779a6d44f04880472e; 3 additions. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 16000 in
theorem colorable (G : SimpleGraph (Fin 11)) (free : G.CliqueFree 4)
    (numbering : ∀ (x y : Fin 11) b, prescribed profile x y = some b → (G.Adj x y ↔ b=true))
    : G.Colorable 4 := by
  classical
  by_contra hard
  have support : Supported 11 := by simp [Supported]
  let a := edgeValue G
  have agrees : ∀ k ∈ allVariables 11, a k = edgeValue G k := fun _ _ => rfl
  apply no_assignment a
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(15,false),(23,false)] ![0,1,2,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(27,false)] ![0,1,3,4] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(15,false),(30,false)] ![0,1,3,7] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(10,true),(11,true)] ![0,1,1,1,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true)] ![0,2,1,1,2,0,0,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(15,true)] ![0,3,1,1,2,2,2,3,0,0,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(23,true),(30,true)] ![1,0,3,3,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(10,true),(27,true)] ![1,2,2,0,0,1,1,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(11,true),(23,true)] ![2,0,3,0,1,1,1,3,2,2,2] (by decide)

end W868.DirectN111x12x23x14x1

#print axioms W868.DirectN111x12x23x14x1.colorable
