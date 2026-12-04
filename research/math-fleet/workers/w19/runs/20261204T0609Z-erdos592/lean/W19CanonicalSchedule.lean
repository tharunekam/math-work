/- SPDX-License-Identifier: Apache-2.0
Numerical graph vertices are determined by a single W4 value. Auxiliary
mark bits on a chosen pair never enter its vertex definition.
-/
import W19PhysicalPair
import W19DecoratedEmission
import W19GraphSampling
namespace W19CanonicalSchedule
open W19FreedomProgram W19EmissionBlocks W19MarkedForest W19FourLevelExtraction
open W19PhysicalPair W19DecoratedEmission W19SortedTimeline W19GraphSampling W19FirstRunGraph

def coords (s : ℕ) : List (ℕ × Fin 4) → List (ℕ × Fin 4)
  | [] => []
  | (t,h)::xs => let n := s+1+t; (n,h)::coords n xs

theorem own_zip (s : ℕ) (ts : List Token) (hs : List (Fin 4)) :
    own s (ts.zip hs) = coords s ((ts.map Prod.fst).zip hs) := by
  induction ts generalizing s hs with
  | nil => rfl
  | cons t ts ih =>
    cases hs with
    | nil => rfl
    | cons h hs => simp [own,coords,ih]

def vertex (height : W4 → List (Fin 4)) (x : W4) : Vertex where
  key := x.len
  leaf := look (coords x.len ((m4.raw x).zip (height x)))

def rawBlocks {x y : W4} (p : Pattern x y) : List Block := (false,p.u)::(true,p.z)::p.gs

structure Scheduled (height : W4 → List (Fin 4)) (x y : W4) where
  p : Pattern x y
  ds : List Decor
  erase_eq : ds.map erase = rawBlocks p
  left : takeSide false ds = (proj false (rawBlocks p)).zip (height x)
  right : takeSide true ds = (proj true (rawBlocks p)).zip (height y)

theorem schedule {x y : W4} (p : Pattern x y) (height : W4 → List (Fin 4))
    (hl : ∀ w, (m4.raw w).length = (height w).length) : Nonempty (Scheduled height x y) := by
  have ax := congrArg List.length (m4.faithful p.paintedA)
  have by' := congrArg List.length (m4.faithful p.paintedB)
  have hx : (proj false (rawBlocks p)).length ≤ (height x).length := by
    simpa [rawBlocks,List.length_map,← hl x] using Nat.le_of_eq ax
  have hy : (proj true (rawBlocks p)).length ≤ (height y).length := by
    simpa [rawBlocks,List.length_map,← hl y] using Nat.le_of_eq by'
  obtain ⟨ds,he,h1,h2⟩ := liftBlocks (rawBlocks p) _ _ (List.map_fst_zip hx) (List.map_fst_zip hy)
  exact ⟨⟨p,ds,he,h1,h2⟩⟩

theorem to_arc {height : W4 → List (Fin 4)} {x y : W4} (s : Scheduled height x y)
    (h : readPair 0 ((events x.len y.len s.ds).map out) = some 52) :
    Arc (vertex height x) (vertex height y) := by
  apply arc_of_schedule _ _ _ _ _ _ s.p.orient h
  · rw [event_keys,s.erase_eq]; exact s.p.chron.1
  · rw [event_side,s.left,if_neg (by decide : ¬false=true),own_zip]
    change look (coords x.len ((m4.raw x).zip (height x))) =
      look (coords x.len (((proj false (rawBlocks s.p)).map Prod.fst).zip (height x)))
    rw [show (proj false (rawBlocks s.p)).map Prod.fst = m4.raw x from m4.faithful s.p.paintedA]
  · rw [event_side,s.right,if_pos rfl,own_zip]
    change look (coords y.len ((m4.raw y).zip (height y))) =
      look (coords y.len (((proj true (rawBlocks s.p)).map Prod.fst).zip (height y)))
    rw [show (proj true (rawBlocks s.p)).map Prod.fst = m4.raw y from m4.faithful s.p.paintedB]

end W19CanonicalSchedule
