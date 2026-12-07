import W868Draft.GraphLeaves
import Mathlib.Data.Fin.VecNotation

namespace W868.CoreFortyTwo

open W868.GraphLeaves W868.CriticalBlocks W868.DimacsPairs W868.SatProfiles Std.Sat

def selectedProfile : Profile := ((1,2,3,4),(1,1,1,1))

/-- Original zero-based DIMACS row numbers and the exact oriented literals
used by the compact refutation of the (1,2,3,4) profile. -/
def graphRows : List (Nat × CNF.Clause Nat) := [
  (773,[(10,false),(12,false),(20,false)]),
  (774,[(10,false),(15,false),(23,false)]),
  (775,[(12,false),(15,false),(36,false)]),
  (782,[(10,false),(13,false),(16,false),(21,false),(24,false),(42,false)]),
  (786,[(10,false),(14,false),(16,false),(22,false),(24,false),(46,false)]),
  (790,[(11,false),(12,false),(16,false),(27,false),(31,false),(37,false)]),
  (791,[(11,false),(12,false),(17,false),(27,false),(32,false),(38,false)]),
  (793,[(11,false),(13,false),(15,false),(28,false),(30,false),(41,false)]),
  (794,[(11,false),(13,false),(16,false),(28,false),(31,false),(42,false)]),
  (795,[(11,false),(13,false),(17,false),(28,false),(32,false),(43,false)]),
  (798,[(11,false),(14,false),(16,false),(29,false),(31,false),(46,false)]),
  (799,[(11,false),(14,false),(17,false),(29,false),(32,false),(47,false)]),
  (877,[(10,true)]),
  (881,[(12,true)]),
  (889,[(15,true)]),
  (890,[(20,true),(21,true),(22,true)]),
  (896,[(20,true),(28,true),(29,true)]),
  (897,[(20,true),(27,true)]),
  (904,[(23,true),(26,true),(31,true),(32,true)]),
  (912,[(23,true),(31,true),(32,true),(33,true)]),
  (913,[(23,true),(30,true)]),
  (946,[(22,true),(29,true),(36,true),(41,true)]),
  (948,[(14,true),(36,true),(41,true)]),
  (957,[(16,true),(17,true),(18,true),(23,true)]),
  (964,[(11,true),(23,true)]),
  (995,[(13,true),(14,true),(36,true)]),
  (1025,[(18,true),(20,true),(23,true),(31,true),(32,true),(36,true)]),
  (1030,[(14,true),(20,true),(28,true)]),
  (1042,[(17,true),(18,true),(20,true),(23,true),(31,true),(36,true)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem graph_rows (G : SimpleGraph (Fin 11)) (free : G.CliqueFree 4) (hard : ¬ G.Colorable 4)
    (numbering : ∀ (x y : Fin 11) b, prescribed selectedProfile x y = some b →
      (G.Adj x y ↔ b=true)) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables 11, a k = edgeValue G k)
    (r : Nat × CNF.Clause Nat) (hr : r ∈ graphRows) : CNF.Clause.eval a r.2 = true := by
  have size : Supported 11 := Or.inr (Or.inl rfl)
  simp only [graphRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clique_leaf size G selectedProfile numbering free a agrees [(10,false),(12,false),(20,false)] ![0,1,2,4] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(10,false),(15,false),(23,false)] ![0,1,2,7] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(12,false),(15,false),(36,false)] ![0,1,4,7] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(10,false),(13,false),(16,false),(21,false),(24,false),(42,false)] ![1,2,5,8] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(10,false),(14,false),(16,false),(22,false),(24,false),(46,false)] ![1,2,6,8] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(12,false),(16,false),(27,false),(31,false),(37,false)] ![1,3,4,8] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(12,false),(17,false),(27,false),(32,false),(38,false)] ![1,3,4,9] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(13,false),(15,false),(28,false),(30,false),(41,false)] ![1,3,5,7] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(13,false),(16,false),(28,false),(31,false),(42,false)] ![1,3,5,8] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(13,false),(17,false),(28,false),(32,false),(43,false)] ![1,3,5,9] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(14,false),(16,false),(29,false),(31,false),(46,false)] ![1,3,6,8] (by decide)
  · exact clique_leaf size G selectedProfile numbering free a agrees [(11,false),(14,false),(17,false),(29,false),(32,false),(47,false)] ![1,3,6,9] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(10,true)] ![0,1,1,0,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(12,true)] ![0,2,1,1,2,0,0,3,3,3,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(15,true)] ![0,3,1,1,2,2,2,3,0,0,0] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(20,true),(21,true),(22,true)] ![1,0,2,1,2,2,2,3,3,3,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(20,true),(28,true),(29,true)] ![1,0,2,1,2,1,1,3,3,3,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(20,true),(27,true)] ![1,0,2,2,2,1,1,3,3,3,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(23,true),(26,true),(31,true),(32,true)] ![1,0,3,1,2,2,2,3,1,1,3] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(23,true),(31,true),(32,true),(33,true)] ![1,0,3,1,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(23,true),(30,true)] ![1,0,3,3,2,2,2,3,1,1,1] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(22,true),(29,true),(36,true),(41,true)] ![2,3,0,0,1,1,0,1,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(14,true),(36,true),(41,true)] ![2,3,0,0,1,1,3,1,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(16,true),(17,true),(18,true),(23,true)] ![0,2,3,0,1,1,1,3,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(11,true),(23,true)] ![2,0,3,0,1,1,1,3,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(13,true),(14,true),(36,true)] ![2,3,0,0,1,3,3,1,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(18,true),(20,true),(23,true),(31,true),(32,true),(36,true)] ![2,0,1,2,1,3,3,1,2,2,0] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(14,true),(20,true),(28,true)] ![3,0,1,3,1,3,0,2,2,2,2] (by decide)
  · exact colour_leaf size G selectedProfile numbering hard a agrees [(17,true),(18,true),(20,true),(23,true),(31,true),(36,true)] ![2,0,1,3,1,2,2,1,3,0,0] (by decide)

end W868.CoreFortyTwo

#print axioms W868.CoreFortyTwo.graph_rows
