/- SPDX-License-Identifier: Apache-2.0
Use an independent numerical seed in the graph coordinate map: neither
its order nor its value is tied to the length of a physical top word.
-/
import W19CanonicalSchedule
namespace W19SeededSchedule
open W19FreedomProgram W19EmissionBlocks W19MarkedForest W19FourLevelExtraction
open W19DecoratedEmission W19SortedTimeline W19GraphSampling W19FirstRunGraph
open W19CanonicalSchedule (coords own_zip)
structure Pattern (a b : ℕ) (x y : W4) where
  u : List Token
  z : List Token
  gs : List Block
  orient : a < b
  firstA : Initial (false,u)
  firstB : Initial (true,z)
  paintedA : m4.paint x (proj false ((false,u)::(true,z)::gs)) (some shapeA)
  paintedB : m4.paint y (proj true ((false,u)::(true,z)::gs)) (some shapeB)
  chron : Chron a b a ((false,u)::(true,z)::gs)
  sides : gs.map Prod.fst = shape 5
  controlled : ∀ g ∈ gs, Controlled g

def vertex (seed : ℕ) (height : W4 → List (Fin 4)) (x : W4) : Vertex where
  key := seed
  leaf := look (coords seed ((m4.raw x).zip (height x)))

def rawBlocks {a b : ℕ} {x y : W4} (p : Pattern a b x y) : List Block := (false,p.u)::(true,p.z)::p.gs

structure Scheduled (a b : ℕ) (height : W4 → List (Fin 4)) (x y : W4) where
  p : Pattern a b x y
  ds : List Decor
  erase_eq : ds.map erase = rawBlocks p
  left : takeSide false ds = (proj false (rawBlocks p)).zip (height x)
  right : takeSide true ds = (proj true (rawBlocks p)).zip (height y)

theorem schedule {a b : ℕ} {x y : W4} (p : Pattern a b x y) (height : W4 → List (Fin 4))
    (hl : ∀ w, (m4.raw w).length = (height w).length) : Nonempty (Scheduled a b height x y) := by
  have ax := congrArg List.length (m4.faithful p.paintedA)
  have by' := congrArg List.length (m4.faithful p.paintedB)
  have hx : (proj false (rawBlocks p)).length ≤ (height x).length := by
    simpa [rawBlocks,List.length_map,← hl x] using Nat.le_of_eq ax
  have hy : (proj true (rawBlocks p)).length ≤ (height y).length := by
    simpa [rawBlocks,List.length_map,← hl y] using Nat.le_of_eq by'
  obtain ⟨ds,he,h1,h2⟩ := liftBlocks (rawBlocks p) _ _ (List.map_fst_zip hx) (List.map_fst_zip hy)
  exact ⟨⟨p,ds,he,h1,h2⟩⟩

theorem to_arc {height : W4 → List (Fin 4)} {a b : ℕ} {x y : W4} (s : Scheduled a b height x y)
    (h : readPair 0 ((events a b s.ds).map out) = some 52) :
    Arc (vertex a height x) (vertex b height y) := by
  apply arc_of_schedule _ _ _ _ _ _ s.p.orient h
  · rw [event_keys,s.erase_eq]; exact s.p.chron.1
  · rw [event_side,s.left,if_neg (by decide : ¬false=true),own_zip]
    change look (coords a ((m4.raw x).zip (height x))) =
      look (coords a (((proj false (rawBlocks s.p)).map Prod.fst).zip (height x)))
    rw [show (proj false (rawBlocks s.p)).map Prod.fst = m4.raw x from m4.faithful s.p.paintedA]
  · rw [event_side,s.right,if_pos rfl,own_zip]
    change look (coords b ((m4.raw y).zip (height y))) =
      look (coords b (((proj true (rawBlocks s.p)).map Prod.fst).zip (height y)))
    rw [show (proj true (rawBlocks s.p)).map Prod.fst = m4.raw y from m4.faithful s.p.paintedB]

end W19SeededSchedule
