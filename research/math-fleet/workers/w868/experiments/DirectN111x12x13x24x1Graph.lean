import W868Draft.DirectDegreeLeaf
import W868Draft.DirectN111x12x13x24x1
import Mathlib.Data.Fin.VecNotation

namespace W868.DirectN111x12x13x24x1

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles W868.GraphLeaves Std.Sat

def profile : Profile := ((1,2,3,4),(1,1,2,1))

/- Direct edge-variable CNF SHA-256 96ed69c3ee60eb95cef4db603c60f3372f235d9e6cda1da71035f091007d0ae7.
RUP SHA-256 6b1effb9ab5cbe3b3ba665f1a3f623b0b6fcf4f654bf341ad24ed2854e95c980; 21 additions. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 16000 in
theorem colorable (G : SimpleGraph (Fin 11)) (free : G.CliqueFree 4)
    (numbering : ∀ (x y : Fin 11) b, prescribed profile x y = some b → (G.Adj x y ↔ b=true))
    (degree : ∀ x : Fin 11, 5 ≤ Nat.card (G.neighborSet x)) : G.Colorable 4 := by
  classical
  by_contra hard
  have support : Supported 11 := by simp [Supported]
  let a := edgeValue G
  have agrees : ∀ k ∈ allVariables 11, a k = edgeValue G k := fun _ _ => rfl
  apply no_assignment a
  · exact degree_leaf support G profile numbering a agrees 5 7 (degree 7)
      [(23,true),(36,true),(45,true)] ({0,1,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 7 (degree 7)
      [(23,true),(41,true),(45,true)] ({0,1,3,4} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 8 (degree 8)
      [(16,true),(31,true)] ({2,4,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 8 (degree 8)
      [(24,true),(31,true)] ({1,4,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 8 (degree 8)
      [(31,true),(46,true)] ({1,2,4,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 8 (degree 8)
      [(37,true),(46,true)] ({1,2,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 9 (degree 9)
      [(17,true),(38,true)] ({2,3,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 9 (degree 9)
      [(25,true),(32,true)] ({1,4,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 9 (degree 9)
      [(25,true),(38,true)] ({1,3,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 9 (degree 9)
      [(32,true),(47,true)] ({1,2,4,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 9 (degree 9)
      [(38,true),(47,true)] ({1,2,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 10 (degree 10)
      [(18,true),(48,true)] ({2,3,4,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 10 (degree 10)
      [(26,true),(33,true)] ({1,4,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 10 (degree 10)
      [(26,true),(39,true)] ({1,3,5,6} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 10 (degree 10)
      [(33,true),(48,true)] ({1,2,4,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact degree_leaf support G profile numbering a agrees 5 10 (degree 10)
      [(39,true),(48,true)] ({1,2,3,5} : Finset (Fin 11)) (by decide) (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(12,false),(20,false)] ![0,1,2,4] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(13,false),(21,false)] ![0,1,2,5] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(15,false),(23,false)] ![0,1,2,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(12,false),(15,false),(36,false)] ![0,1,4,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(13,false),(15,false),(41,false)] ![0,1,5,7] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(16,false),(22,false),(24,false),(46,false)] ![1,2,6,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(17,false),(22,false),(25,false),(47,false)] ![1,2,6,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(10,false),(14,false),(18,false),(22,false),(26,false),(48,false)] ![1,2,6,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(16,false),(27,false),(31,false),(37,false)] ![1,3,4,8] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(17,false),(27,false),(32,false),(38,false)] ![1,3,4,9] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(12,false),(18,false),(27,false),(33,false),(39,false)] ![1,3,4,10] (by decide)
  · exact clique_leaf support G profile numbering free a agrees [(11,false),(14,false),(15,false),(29,false),(30,false),(45,false)] ![1,3,6,7] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(10,true)] ![0,1,1,0,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true),(13,true),(14,true)] ![0,2,1,1,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true),(13,true)] ![0,2,1,1,2,2,0,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(15,true),(17,true),(18,true)] ![0,3,1,1,2,2,2,3,0,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(15,true),(17,true)] ![0,3,1,1,2,2,2,3,0,3,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(15,true)] ![0,3,1,1,2,2,2,3,0,0,0] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(20,true),(21,true),(29,true)] ![1,0,2,1,2,2,1,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(23,true),(30,true)] ![1,0,3,3,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(14,true),(20,true)] ![1,0,2,1,2,0,0,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(20,true),(22,true)] ![1,0,2,1,2,0,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(13,true),(20,true),(27,true)] ![1,0,2,2,2,0,1,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(11,true),(23,true)] ![1,3,2,3,0,0,0,2,1,1,1] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(17,true),(18,true),(23,true),(24,true)] ![1,3,2,1,0,0,0,2,2,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(14,true),(20,true),(21,true)] ![0,2,1,0,1,1,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true),(14,true),(21,true)] ![0,2,1,0,2,1,2,3,3,3,3] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(16,true),(17,true),(18,true),(23,true)] ![0,2,3,0,1,1,1,3,2,2,2] (by decide)
  · exact colour_leaf support G profile numbering hard a agrees [(12,true),(21,true),(29,true)] ![3,0,1,3,0,1,3,2,2,2,2] (by decide)

end W868.DirectN111x12x13x24x1

#print axioms W868.DirectN111x12x13x24x1.colorable
