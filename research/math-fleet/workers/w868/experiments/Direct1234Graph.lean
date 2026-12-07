import W868Draft.DirectDegreeLeaf
import W868Draft.Direct1234
import Mathlib.Data.Fin.VecNotation

namespace W868.Direct1234

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles W868.GraphLeaves Std.Sat

def profile : Profile := ((1,2,3,4),(1,1,1,1))

/- Direct edge-variable CNF SHA-256 9aaa0b9a0c6c0f76027494afe6f00eee89a06f3d0859e1ffb5b4beba53043a10.
RUP SHA-256 ac4e48e1e99a66a608caa6f1dd241eb224c05aa8fd3c572863ed6742d0b5145d; 39 additions. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 16000 in
theorem colorable (G : SimpleGraph (Fin 11)) (free : G.CliqueFree 4)
    (numbering : ∀ (x y : Fin 11) b, prescribed profile x y = some b → (G.Adj x y ↔ b=true))
    (degree : ∀ x : Fin 11, 4 ≤ Nat.card (G.neighborSet x)) : G.Colorable 4 := by
  classical
  by_contra hard
  have support : Supported 11 := by simp [Supported]
  let a := edgeValue G
  have agrees : ∀ k ∈ allVariables 11, a k = edgeValue G k := fun _ _ => rfl
  apply no_assignment a
  · exact degree_leaf support G profile numbering a agrees 4 7 (degree 7)
      [(23,true),(36,true),(41,true),(45,true)] ({0,1,3} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 8 (degree 8)
      [(24,true),(37,true),(42,true)] ({1,3,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 8 (degree 8)
      [(24,true),(37,true),(46,true)] ({1,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 8 (degree 8)
      [(37,true),(42,true),(46,true)] ({1,2,3} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 9 (degree 9)
      [(25,true),(38,true),(43,true)] ({1,3,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 9 (degree 9)
      [(25,true),(38,true),(47,true)] ({1,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 9 (degree 9)
      [(38,true),(43,true),(47,true)] ({1,2,3} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 10 (degree 10)
      [(26,true),(39,true),(44,true)] ({1,3,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 10 (degree 10)
      [(26,true),(39,true),(48,true)] ({1,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 4 10 (degree 10)
      [(39,true),(44,true),(48,true)] ({1,2,3} : Finset (Fin 11)) (by decide) (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(12,false),(20,false)] ![0,1,2,4] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(15,false),(23,false)] ![0,1,2,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(12,false),(15,false),(36,false)] ![0,1,4,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(13,false),(16,false),(21,false),(24,false),(42,false)] ![1,2,5,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(13,false),(17,false),(21,false),(25,false),(43,false)] ![1,2,5,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(13,false),(18,false),(21,false),(26,false),(44,false)] ![1,2,5,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(16,false),(22,false),(24,false),(46,false)] ![1,2,6,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(17,false),(22,false),(25,false),(47,false)] ![1,2,6,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(18,false),(22,false),(26,false),(48,false)] ![1,2,6,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(16,false),(27,false),(31,false),(37,false)] ![1,3,4,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(17,false),(27,false),(32,false),(38,false)] ![1,3,4,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(18,false),(27,false),(33,false),(39,false)] ![1,3,4,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(13,false),(15,false),(28,false),(30,false),(41,false)] ![1,3,5,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(13,false),(16,false),(28,false),(31,false),(42,false)] ![1,3,5,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(13,false),(17,false),(28,false),(32,false),(43,false)] ![1,3,5,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(13,false),(18,false),(28,false),(33,false),(44,false)] ![1,3,5,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(14,false),(15,false),(29,false),(30,false),(45,false)] ![1,3,6,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(14,false),(16,false),(29,false),(31,false),(46,false)] ![1,3,6,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(14,false),(17,false),(29,false),(32,false),(47,false)] ![1,3,6,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(14,false),(18,false),(29,false),(33,false),(48,false)] ![1,3,6,10] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(10,true)] ![0,1,1,0,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true)] ![0,2,1,1,2,0,0,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(15,true)] ![0,3,1,1,2,2,2,3,0,0,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(20,true),(28,true),(29,true)] ![1,0,2,1,2,1,1,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(20,true),(27,true)] ![1,0,2,2,2,1,1,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(23,true),(31,true),(32,true),(33,true)] ![1,0,3,1,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(23,true),(30,true)] ![1,0,3,3,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(22,true),(29,true),(36,true),(41,true)] ![2,3,0,0,1,1,0,1,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(14,true),(36,true),(41,true)] ![2,3,0,0,1,1,3,1,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(16,true),(17,true),(18,true),(23,true)] ![0,2,3,0,1,1,1,3,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(11,true),(23,true)] ![2,0,3,0,1,1,1,3,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(14,true),(36,true)] ![2,3,0,0,1,3,3,1,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(18,true),(20,true),(23,true),(31,true),(32,true),(36,true)] ![2,0,1,2,1,3,3,1,2,2,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(14,true),(20,true),(28,true)] ![3,0,1,3,1,3,0,2,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(17,true),(18,true),(20,true),(23,true),(31,true),(36,true)] ![2,0,1,3,1,2,2,1,3,0,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(23,true),(25,true),(31,true),(33,true)] ![1,0,3,1,2,2,2,3,1,3,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(17,true),(20,true),(23,true),(31,true),(33,true),(36,true)] ![2,0,1,2,1,3,3,1,2,0,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(16,true),(18,true),(20,true),(23,true),(32,true),(36,true)] ![2,0,1,3,1,2,2,1,0,3,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(16,true),(17,true),(20,true),(23,true),(33,true),(36,true)] ![2,0,1,3,1,2,2,1,0,0,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(16,true),(20,true),(23,true),(32,true),(33,true),(36,true)] ![2,0,1,2,1,3,3,1,0,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(21,true),(28,true),(36,true),(45,true)] ![2,3,0,0,1,0,1,1,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(36,true),(45,true)] ![2,3,0,0,1,3,1,1,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(20,true),(29,true)] ![3,0,1,3,1,0,3,2,2,2,2] (by decide)

end W868.Direct1234

#print axioms W868.Direct1234.colorable
