import Mathlib.Tactic
import Mathlib.Data.Matrix.Notation

namespace Erdos132.Seven

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev SevenGraph := Fin 7 → Fin 7 → Bool

/-- Each list entry represents an unordered edge. Loops are ignored. -/
def sevenEdge (a b u v : Fin 7) : Bool :=
  decide (u ≠ v ∧ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)))

def sevenInsert (g : SevenGraph) (a b : Fin 7) : SevenGraph :=
  fun u v => sevenEdge a b u v || g u v

def sevenAdj : List (Fin 7 × Fin 7) → SevenGraph
  | [] => fun _ _ => false
  | (a,b)::l => sevenInsert (sevenAdj l) a b

def SevenIso (p : Fin 7 → Fin 7) (g h : SevenGraph) : Prop :=
  (∀ i j, p i = p j → i=j) ∧ (∀ i, ∃ j, p j=i) ∧
    ∀ i j, g (p i) (p j)=h i j

instance (p : Fin 7 → Fin 7) (g h : SevenGraph) : Decidable (SevenIso p g h) := by
  unfold SevenIso
  infer_instance

def IndependentFour (p : Fin 4 → Fin 7) (g : SevenGraph) : Prop :=
  (∀ i j, p i = p j → i=j) ∧ ∀ i j, i ≠ j → g (p i) (p j)=false

instance (p : Fin 4 → Fin 7) (g : SevenGraph) : Decidable (IndependentFour p g) := by
  unfold IndependentFour
  infer_instance

-- Forty representatives of graphs with at most five edges on seven vertices.
-- No completeness assumption about the external enumeration is used:
-- the extension table below proves closure under inserting one more edge.
def sevenRepList (k : Fin 40) : List (Fin 7 × Fin 7) :=
  ![[],[(0,1)],[(0,1),(0,2)],[(0,3),(1,2)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2)],[(0,1),(0,3),(1,2)],[(0,3),(0,4),(1,2)],[(0,5),(1,4),(2,3)],[(0,1),(0,2),(0,3),(0,4)],[(0,1),(0,2),(0,3),(1,2)],[(0,1),(0,3),(0,4),(1,2)],[(0,3),(0,4),(0,5),(1,2)],[(0,4),(1,2),(1,3),(2,3)],[(0,2),(0,3),(1,2),(1,3)],[(0,2),(0,4),(1,2),(1,3)],[(0,1),(0,5),(1,4),(2,3)],[(0,4),(0,5),(1,2),(1,3)],[(0,5),(0,6),(1,4),(2,3)],[(0,1),(0,2),(0,3),(0,4),(0,5)],[(0,1),(0,2),(0,3),(0,4),(1,2)],[(0,1),(0,3),(0,4),(0,5),(1,2)],[(0,3),(0,4),(0,5),(0,6),(1,2)],[(0,1),(0,2),(0,3),(1,2),(1,3)],[(0,1),(0,2),(0,4),(1,2),(1,3)],[(0,1),(0,4),(1,2),(1,3),(2,3)],[(0,2),(0,3),(0,5),(1,4),(2,3)],[(0,1),(0,4),(0,5),(1,2),(1,3)],[(0,2),(0,3),(0,4),(1,2),(1,3)],[(0,2),(0,4),(0,5),(1,2),(1,3)],[(0,1),(0,2),(0,5),(1,4),(2,3)],[(0,1),(0,5),(0,6),(1,4),(2,3)],[(0,4),(0,5),(0,6),(1,2),(1,3)],[(0,4),(0,5),(1,2),(1,3),(2,3)],[(0,6),(1,5),(2,3),(2,4),(3,4)],[(0,4),(0,5),(1,4),(1,5),(2,3)],[(0,3),(0,4),(1,2),(1,4),(2,3)],[(0,3),(0,5),(1,2),(1,4),(2,3)],[(0,4),(0,6),(1,4),(1,5),(2,3)],[(0,5),(0,6),(1,2),(1,4),(2,3)]] k

def sevenRep (k : Fin 40) : SevenGraph := sevenAdj (sevenRepList k)
def sevenLevel (k : Fin 40) : ℕ := (sevenRepList k).length

def sevenIndex (i j : Fin 7) : Fin 22 :=
  ![![21,0,1,2,3,4,5],![0,21,6,7,8,9,10],![1,6,21,11,12,13,14],![2,7,11,21,15,16,17],![3,8,12,15,21,18,19],![4,9,13,16,18,21,20],![5,10,14,17,19,20,21]] i j

-- Entry gives a representative and a relabeling from that representative
-- to the old graph with the indicated edge inserted.
def sevenExtend (k : Fin 40) (e : Fin 22) : Fin 40 × (Fin 7 → Fin 7) :=
  match k.val with
  | 0 => ![(1,![0,1,2,3,4,5,6]),(1,![0,2,1,3,4,5,6]),(1,![0,3,1,2,4,5,6]),(1,![0,4,1,2,3,5,6]),(1,![0,5,1,2,3,4,6]),(1,![0,6,1,2,3,4,5]),(1,![1,2,0,3,4,5,6]),(1,![1,3,0,2,4,5,6]),(1,![1,4,0,2,3,5,6]),(1,![1,5,0,2,3,4,6]),(1,![1,6,0,2,3,4,5]),(1,![2,3,0,1,4,5,6]),(1,![2,4,0,1,3,5,6]),(1,![2,5,0,1,3,4,6]),(1,![2,6,0,1,3,4,5]),(1,![3,4,0,1,2,5,6]),(1,![3,5,0,1,2,4,6]),(1,![3,6,0,1,2,4,5]),(1,![4,5,0,1,2,3,6]),(1,![4,6,0,1,2,3,5]),(1,![5,6,0,1,2,3,4]),(0,![0,1,2,3,4,5,6])] e
  | 1 => ![(1,![0,1,2,3,4,5,6]),(2,![0,1,2,3,4,5,6]),(2,![0,1,3,2,4,5,6]),(2,![0,1,4,2,3,5,6]),(2,![0,1,5,2,3,4,6]),(2,![0,1,6,2,3,4,5]),(2,![1,0,2,3,4,5,6]),(2,![1,0,3,2,4,5,6]),(2,![1,0,4,2,3,5,6]),(2,![1,0,5,2,3,4,6]),(2,![1,0,6,2,3,4,5]),(3,![0,2,3,1,4,5,6]),(3,![0,2,4,1,3,5,6]),(3,![0,2,5,1,3,4,6]),(3,![0,2,6,1,3,4,5]),(3,![0,3,4,1,2,5,6]),(3,![0,3,5,1,2,4,6]),(3,![0,3,6,1,2,4,5]),(3,![0,4,5,1,2,3,6]),(3,![0,4,6,1,2,3,5]),(3,![0,5,6,1,2,3,4]),(1,![0,1,2,3,4,5,6])] e
  | 2 => ![(2,![0,1,2,3,4,5,6]),(2,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(4,![0,1,2,4,3,5,6]),(4,![0,1,2,5,3,4,6]),(4,![0,1,2,6,3,4,5]),(5,![0,1,2,3,4,5,6]),(6,![0,1,3,2,4,5,6]),(6,![0,1,4,2,3,5,6]),(6,![0,1,5,2,3,4,6]),(6,![0,1,6,2,3,4,5]),(6,![0,2,3,1,4,5,6]),(6,![0,2,4,1,3,5,6]),(6,![0,2,5,1,3,4,6]),(6,![0,2,6,1,3,4,5]),(7,![0,3,4,1,2,5,6]),(7,![0,3,5,1,2,4,6]),(7,![0,3,6,1,2,4,5]),(7,![0,4,5,1,2,3,6]),(7,![0,4,6,1,2,3,5]),(7,![0,5,6,1,2,3,4]),(2,![0,1,2,3,4,5,6])] e
  | 3 => ![(6,![0,1,2,3,4,5,6]),(6,![0,2,1,3,4,5,6]),(3,![0,1,2,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(7,![0,1,2,3,5,4,6]),(7,![0,1,2,3,6,4,5]),(3,![0,1,2,3,4,5,6]),(6,![1,3,0,2,4,5,6]),(7,![1,0,3,2,4,5,6]),(7,![1,0,3,2,5,4,6]),(7,![1,0,3,2,6,4,5]),(6,![2,3,0,1,4,5,6]),(7,![2,0,3,1,4,5,6]),(7,![2,0,3,1,5,4,6]),(7,![2,0,3,1,6,4,5]),(7,![3,1,2,0,4,5,6]),(7,![3,1,2,0,5,4,6]),(7,![3,1,2,0,6,4,5]),(8,![0,1,4,5,2,3,6]),(8,![0,1,4,6,2,3,5]),(8,![0,1,5,6,2,3,4]),(3,![0,1,2,3,4,5,6])] e
  | 4 => ![(4,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,5,4,6]),(9,![0,1,2,3,6,4,5]),(10,![0,1,2,3,4,5,6]),(10,![0,1,3,2,4,5,6]),(11,![0,1,4,2,3,5,6]),(11,![0,1,5,2,3,4,6]),(11,![0,1,6,2,3,4,5]),(10,![0,2,3,1,4,5,6]),(11,![0,2,4,1,3,5,6]),(11,![0,2,5,1,3,4,6]),(11,![0,2,6,1,3,4,5]),(11,![0,3,4,1,2,5,6]),(11,![0,3,5,1,2,4,6]),(11,![0,3,6,1,2,4,5]),(12,![0,4,5,1,2,3,6]),(12,![0,4,6,1,2,3,5]),(12,![0,5,6,1,2,3,4]),(4,![0,1,2,3,4,5,6])] e
  | 5 => ![(5,![0,1,2,3,4,5,6]),(5,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(10,![0,1,2,4,3,5,6]),(10,![0,1,2,5,3,4,6]),(10,![0,1,2,6,3,4,5]),(5,![0,1,2,3,4,5,6]),(10,![1,0,2,3,4,5,6]),(10,![1,0,2,4,3,5,6]),(10,![1,0,2,5,3,4,6]),(10,![1,0,2,6,3,4,5]),(10,![2,0,1,3,4,5,6]),(10,![2,0,1,4,3,5,6]),(10,![2,0,1,5,3,4,6]),(10,![2,0,1,6,3,4,5]),(13,![3,0,1,2,4,5,6]),(13,![3,0,1,2,5,4,6]),(13,![3,0,1,2,6,4,5]),(13,![4,0,1,2,5,3,6]),(13,![4,0,1,2,6,3,5]),(13,![5,0,1,2,6,3,4]),(5,![0,1,2,3,4,5,6])] e
  | 6 => ![(6,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(6,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(11,![0,1,2,3,5,4,6]),(11,![0,1,2,3,6,4,5]),(6,![0,1,2,3,4,5,6]),(10,![1,0,3,2,4,5,6]),(11,![1,0,3,2,4,5,6]),(11,![1,0,3,2,5,4,6]),(11,![1,0,3,2,6,4,5]),(14,![0,2,1,3,4,5,6]),(15,![0,2,1,4,3,5,6]),(15,![0,2,1,5,3,4,6]),(15,![0,2,1,6,3,4,5]),(15,![1,3,0,4,2,5,6]),(15,![1,3,0,5,2,4,6]),(15,![1,3,0,6,2,4,5]),(16,![0,1,4,5,2,3,6]),(16,![0,1,4,6,2,3,5]),(16,![0,1,5,6,2,3,4]),(6,![0,1,2,3,4,5,6])] e
  | 7 => ![(11,![0,1,2,3,4,5,6]),(11,![0,2,1,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,6,5]),(7,![0,1,2,3,4,5,6]),(15,![0,1,3,2,4,5,6]),(15,![0,1,4,2,3,5,6]),(17,![0,1,2,5,3,4,6]),(17,![0,1,2,6,3,4,5]),(15,![0,2,3,1,4,5,6]),(15,![0,2,4,1,3,5,6]),(17,![0,2,1,5,3,4,6]),(17,![0,2,1,6,3,4,5]),(13,![1,0,3,4,2,5,6]),(16,![0,3,1,2,5,4,6]),(16,![0,3,1,2,6,4,5]),(16,![0,4,1,2,5,3,6]),(16,![0,4,1,2,6,3,5]),(18,![0,1,5,6,2,3,4]),(7,![0,1,2,3,4,5,6])] e
  | 8 => ![(16,![0,1,2,3,4,5,6]),(16,![0,2,1,4,3,5,6]),(16,![0,3,1,4,2,5,6]),(16,![0,4,2,3,1,5,6]),(8,![0,1,2,3,4,5,6]),(18,![0,1,2,3,4,5,6]),(16,![1,2,0,5,3,4,6]),(16,![1,3,0,5,2,4,6]),(8,![0,1,2,3,4,5,6]),(16,![1,5,2,3,0,4,6]),(18,![1,0,2,3,5,4,6]),(8,![0,1,2,3,4,5,6]),(16,![2,4,0,5,1,3,6]),(16,![2,5,1,4,0,3,6]),(18,![2,0,1,4,5,3,6]),(16,![3,4,0,5,1,2,6]),(16,![3,5,1,4,0,2,6]),(18,![3,0,1,4,5,2,6]),(16,![4,5,2,3,0,1,6]),(18,![4,0,2,3,5,1,6]),(18,![5,1,2,3,4,0,6]),(8,![0,1,2,3,4,5,6])] e
  | 9 => ![(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(19,![0,1,2,3,4,5,6]),(19,![0,1,2,3,4,6,5]),(20,![0,1,2,3,4,5,6]),(20,![0,1,3,2,4,5,6]),(20,![0,1,4,2,3,5,6]),(21,![0,1,5,2,3,4,6]),(21,![0,1,6,2,3,4,5]),(20,![0,2,3,1,4,5,6]),(20,![0,2,4,1,3,5,6]),(21,![0,2,5,1,3,4,6]),(21,![0,2,6,1,3,4,5]),(20,![0,3,4,1,2,5,6]),(21,![0,3,5,1,2,4,6]),(21,![0,3,6,1,2,4,5]),(21,![0,4,5,1,2,3,6]),(21,![0,4,6,1,2,3,5]),(22,![0,5,6,1,2,3,4]),(9,![0,1,2,3,4,5,6])] e
  | 10 => ![(10,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(20,![0,1,2,3,4,5,6]),(20,![0,1,2,3,5,4,6]),(20,![0,1,2,3,6,4,5]),(10,![0,1,2,3,4,5,6]),(23,![0,1,2,3,4,5,6]),(24,![0,1,2,4,3,5,6]),(24,![0,1,2,5,3,4,6]),(24,![0,1,2,6,3,4,5]),(23,![0,2,1,3,4,5,6]),(24,![0,2,1,4,3,5,6]),(24,![0,2,1,5,3,4,6]),(24,![0,2,1,6,3,4,5]),(25,![3,0,1,2,4,5,6]),(25,![3,0,1,2,5,4,6]),(25,![3,0,1,2,6,4,5]),(26,![0,4,1,2,5,3,6]),(26,![0,4,1,2,6,3,5]),(26,![0,5,1,2,6,3,4]),(10,![0,1,2,3,4,5,6])] e
  | 11 => ![(11,![0,1,2,3,4,5,6]),(20,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(21,![0,1,2,3,4,5,6]),(21,![0,1,2,3,4,6,5]),(11,![0,1,2,3,4,5,6]),(24,![0,1,3,2,4,5,6]),(24,![0,1,4,2,3,5,6]),(27,![0,1,2,5,3,4,6]),(27,![0,1,2,6,3,4,5]),(28,![0,2,1,3,4,5,6]),(28,![0,2,1,4,3,5,6]),(29,![0,2,1,5,3,4,6]),(29,![0,2,1,6,3,4,5]),(25,![1,0,3,4,2,5,6]),(30,![0,1,3,5,2,4,6]),(30,![0,1,3,6,2,4,5]),(30,![0,1,4,5,2,3,6]),(30,![0,1,4,6,2,3,5]),(31,![0,1,5,6,2,3,4]),(11,![0,1,2,3,4,5,6])] e
  | 12 => ![(21,![0,1,2,3,4,5,6]),(21,![0,2,1,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(22,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(29,![0,1,3,2,4,5,6]),(29,![0,1,4,2,3,5,6]),(29,![0,1,5,2,3,4,6]),(32,![0,1,2,6,3,4,5]),(29,![0,2,3,1,4,5,6]),(29,![0,2,4,1,3,5,6]),(29,![0,2,5,1,3,4,6]),(32,![0,2,1,6,3,4,5]),(26,![0,1,3,4,2,5,6]),(26,![0,1,3,5,2,4,6]),(31,![0,3,1,2,6,4,5]),(26,![0,1,4,5,2,3,6]),(31,![0,4,1,2,6,3,5]),(31,![0,5,1,2,6,3,4]),(12,![0,1,2,3,4,5,6])] e
  | 13 => ![(25,![0,1,2,3,4,5,6]),(25,![0,2,1,3,4,5,6]),(25,![0,3,1,2,4,5,6]),(13,![0,1,2,3,4,5,6]),(33,![0,1,2,3,4,5,6]),(33,![0,1,2,3,4,6,5]),(13,![0,1,2,3,4,5,6]),(13,![0,1,2,3,4,5,6]),(25,![4,1,2,3,0,5,6]),(26,![1,0,2,3,4,5,6]),(26,![1,0,2,3,4,6,5]),(13,![0,1,2,3,4,5,6]),(25,![4,2,1,3,0,5,6]),(26,![2,0,1,3,4,5,6]),(26,![2,0,1,3,4,6,5]),(25,![4,3,1,2,0,5,6]),(26,![3,0,1,2,4,5,6]),(26,![3,0,1,2,4,6,5]),(33,![4,1,2,3,0,5,6]),(33,![4,1,2,3,0,6,5]),(34,![0,5,1,2,3,6,4]),(13,![0,1,2,3,4,5,6])] e
  | 14 => ![(23,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(28,![0,1,2,3,4,5,6]),(28,![0,1,2,3,5,4,6]),(28,![0,1,2,3,6,4,5]),(14,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(28,![1,0,2,3,4,5,6]),(28,![1,0,2,3,5,4,6]),(28,![1,0,2,3,6,4,5]),(23,![2,3,0,1,4,5,6]),(28,![2,3,0,1,4,5,6]),(28,![2,3,0,1,5,4,6]),(28,![2,3,0,1,6,4,5]),(28,![3,2,0,1,4,5,6]),(28,![3,2,0,1,5,4,6]),(28,![3,2,0,1,6,4,5]),(35,![0,1,4,5,2,3,6]),(35,![0,1,4,6,2,3,5]),(35,![0,1,5,6,2,3,4]),(14,![0,1,2,3,4,5,6])] e
  | 15 => ![(24,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(28,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,6,5]),(15,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(28,![1,0,2,4,3,5,6]),(29,![1,0,2,4,3,5,6]),(29,![1,0,2,4,3,6,5]),(25,![0,2,1,3,4,5,6]),(25,![1,2,0,4,3,5,6]),(30,![2,0,1,3,4,5,6]),(30,![2,0,1,3,4,6,5]),(36,![0,1,3,4,2,5,6]),(37,![0,3,1,2,5,4,6]),(37,![0,3,1,2,6,4,5]),(37,![1,4,0,2,5,3,6]),(37,![1,4,0,2,6,3,5]),(38,![0,1,5,6,2,3,4]),(15,![0,1,2,3,4,5,6])] e
  | 16 => ![(16,![0,1,2,3,4,5,6]),(30,![0,1,2,3,4,5,6]),(30,![0,1,3,2,4,5,6]),(26,![0,2,1,4,3,5,6]),(16,![0,1,2,3,4,5,6]),(31,![0,1,2,3,4,5,6]),(30,![1,0,2,3,5,4,6]),(30,![1,0,3,2,5,4,6]),(16,![0,1,2,3,4,5,6]),(26,![1,2,0,5,3,4,6]),(31,![1,0,2,3,5,4,6]),(16,![0,1,2,3,4,5,6]),(37,![0,2,4,1,3,5,6]),(37,![2,1,0,5,4,3,6]),(39,![2,0,1,4,5,3,6]),(37,![0,3,4,1,2,5,6]),(37,![3,1,0,5,4,2,6]),(39,![3,0,1,4,5,2,6]),(35,![0,4,2,3,1,5,6]),(38,![0,4,2,3,1,6,5]),(38,![1,5,2,3,0,6,4]),(16,![0,1,2,3,4,5,6])] e
  | 17 => ![(27,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,5,6]),(29,![0,1,3,2,4,5,6]),(17,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(32,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(29,![1,0,4,5,2,3,6]),(29,![1,0,5,4,2,3,6]),(32,![1,0,4,5,2,3,6]),(33,![0,1,2,3,4,5,6]),(37,![0,1,2,4,3,5,6]),(37,![0,1,2,5,3,4,6]),(39,![0,1,2,6,3,4,5]),(37,![0,1,3,4,2,5,6]),(37,![0,1,3,5,2,4,6]),(39,![0,1,3,6,2,4,5]),(33,![1,0,4,5,2,3,6]),(39,![1,0,4,6,5,2,3]),(39,![1,0,5,6,4,2,3]),(17,![0,1,2,3,4,5,6])] e
  | 18 => ![(31,![0,1,2,3,4,5,6]),(31,![0,2,1,4,3,5,6]),(31,![0,3,1,4,2,5,6]),(31,![0,4,2,3,1,5,6]),(18,![0,1,2,3,4,5,6]),(18,![0,1,2,3,4,5,6]),(39,![0,1,2,3,4,5,6]),(39,![0,1,3,2,4,5,6]),(18,![0,1,2,3,4,5,6]),(38,![0,1,2,3,5,4,6]),(38,![0,1,2,3,6,4,5]),(18,![0,1,2,3,4,5,6]),(39,![0,2,4,1,3,5,6]),(38,![0,2,1,4,5,3,6]),(38,![0,2,1,4,6,3,5]),(39,![0,3,4,1,2,5,6]),(38,![0,3,1,4,5,2,6]),(38,![0,3,1,4,6,2,5]),(38,![0,4,2,3,5,1,6]),(38,![0,4,2,3,6,1,5]),(34,![1,2,0,5,6,3,4]),(18,![0,1,2,3,4,5,6])] e
  | _ => (0, id)

def SevenStepOK (k : Fin 40) (a b : Fin 7) : Prop :=
  let w := sevenExtend k (sevenIndex a b)
  sevenLevel w.1 ≤ sevenLevel k + 1 ∧
    SevenIso w.2 (sevenInsert (sevenRep k) a b) (sevenRep w.1)

instance (k : Fin 40) (a b : Fin 7) : Decidable (SevenStepOK k a b) := by
  unfold SevenStepOK
  infer_instance

-- Each block independently checks 49 edge insertions, the relabeling,
-- and the exact full adjacency matrix, using kernel computation only.
private theorem seven_step_0 : ∀ a b : Fin 7, sevenLevel 0<5 → SevenStepOK 0 a b := by decide
private theorem seven_step_1 : ∀ a b : Fin 7, sevenLevel 1<5 → SevenStepOK 1 a b := by decide
private theorem seven_step_2 : ∀ a b : Fin 7, sevenLevel 2<5 → SevenStepOK 2 a b := by decide
private theorem seven_step_3 : ∀ a b : Fin 7, sevenLevel 3<5 → SevenStepOK 3 a b := by decide
private theorem seven_step_4 : ∀ a b : Fin 7, sevenLevel 4<5 → SevenStepOK 4 a b := by decide
private theorem seven_step_5 : ∀ a b : Fin 7, sevenLevel 5<5 → SevenStepOK 5 a b := by decide
private theorem seven_step_6 : ∀ a b : Fin 7, sevenLevel 6<5 → SevenStepOK 6 a b := by decide
private theorem seven_step_7 : ∀ a b : Fin 7, sevenLevel 7<5 → SevenStepOK 7 a b := by decide
private theorem seven_step_8 : ∀ a b : Fin 7, sevenLevel 8<5 → SevenStepOK 8 a b := by decide
private theorem seven_step_9 : ∀ a b : Fin 7, sevenLevel 9<5 → SevenStepOK 9 a b := by decide
private theorem seven_step_10 : ∀ a b : Fin 7, sevenLevel 10<5 → SevenStepOK 10 a b := by decide
private theorem seven_step_11 : ∀ a b : Fin 7, sevenLevel 11<5 → SevenStepOK 11 a b := by decide
private theorem seven_step_12 : ∀ a b : Fin 7, sevenLevel 12<5 → SevenStepOK 12 a b := by decide
private theorem seven_step_13 : ∀ a b : Fin 7, sevenLevel 13<5 → SevenStepOK 13 a b := by decide
private theorem seven_step_14 : ∀ a b : Fin 7, sevenLevel 14<5 → SevenStepOK 14 a b := by decide
private theorem seven_step_15 : ∀ a b : Fin 7, sevenLevel 15<5 → SevenStepOK 15 a b := by decide
private theorem seven_step_16 : ∀ a b : Fin 7, sevenLevel 16<5 → SevenStepOK 16 a b := by decide
private theorem seven_step_17 : ∀ a b : Fin 7, sevenLevel 17<5 → SevenStepOK 17 a b := by decide
private theorem seven_step_18 : ∀ a b : Fin 7, sevenLevel 18<5 → SevenStepOK 18 a b := by decide
private theorem seven_step_19 : ∀ a b : Fin 7, sevenLevel 19<5 → SevenStepOK 19 a b := by decide
private theorem seven_step_20 : ∀ a b : Fin 7, sevenLevel 20<5 → SevenStepOK 20 a b := by decide
private theorem seven_step_21 : ∀ a b : Fin 7, sevenLevel 21<5 → SevenStepOK 21 a b := by decide
private theorem seven_step_22 : ∀ a b : Fin 7, sevenLevel 22<5 → SevenStepOK 22 a b := by decide
private theorem seven_step_23 : ∀ a b : Fin 7, sevenLevel 23<5 → SevenStepOK 23 a b := by decide
private theorem seven_step_24 : ∀ a b : Fin 7, sevenLevel 24<5 → SevenStepOK 24 a b := by decide
private theorem seven_step_25 : ∀ a b : Fin 7, sevenLevel 25<5 → SevenStepOK 25 a b := by decide
private theorem seven_step_26 : ∀ a b : Fin 7, sevenLevel 26<5 → SevenStepOK 26 a b := by decide
private theorem seven_step_27 : ∀ a b : Fin 7, sevenLevel 27<5 → SevenStepOK 27 a b := by decide
private theorem seven_step_28 : ∀ a b : Fin 7, sevenLevel 28<5 → SevenStepOK 28 a b := by decide
private theorem seven_step_29 : ∀ a b : Fin 7, sevenLevel 29<5 → SevenStepOK 29 a b := by decide
private theorem seven_step_30 : ∀ a b : Fin 7, sevenLevel 30<5 → SevenStepOK 30 a b := by decide
private theorem seven_step_31 : ∀ a b : Fin 7, sevenLevel 31<5 → SevenStepOK 31 a b := by decide
private theorem seven_step_32 : ∀ a b : Fin 7, sevenLevel 32<5 → SevenStepOK 32 a b := by decide
private theorem seven_step_33 : ∀ a b : Fin 7, sevenLevel 33<5 → SevenStepOK 33 a b := by decide
private theorem seven_step_34 : ∀ a b : Fin 7, sevenLevel 34<5 → SevenStepOK 34 a b := by decide
private theorem seven_step_35 : ∀ a b : Fin 7, sevenLevel 35<5 → SevenStepOK 35 a b := by decide
private theorem seven_step_36 : ∀ a b : Fin 7, sevenLevel 36<5 → SevenStepOK 36 a b := by decide
private theorem seven_step_37 : ∀ a b : Fin 7, sevenLevel 37<5 → SevenStepOK 37 a b := by decide
private theorem seven_step_38 : ∀ a b : Fin 7, sevenLevel 38<5 → SevenStepOK 38 a b := by decide
private theorem seven_step_39 : ∀ a b : Fin 7, sevenLevel 39<5 → SevenStepOK 39 a b := by decide

theorem seven_step (k : Fin 40) (a b : Fin 7) (h : sevenLevel k<5) :
    SevenStepOK k a b := by
  fin_cases k
  · exact seven_step_0 a b h
  · exact seven_step_1 a b h
  · exact seven_step_2 a b h
  · exact seven_step_3 a b h
  · exact seven_step_4 a b h
  · exact seven_step_5 a b h
  · exact seven_step_6 a b h
  · exact seven_step_7 a b h
  · exact seven_step_8 a b h
  · exact seven_step_9 a b h
  · exact seven_step_10 a b h
  · exact seven_step_11 a b h
  · exact seven_step_12 a b h
  · exact seven_step_13 a b h
  · exact seven_step_14 a b h
  · exact seven_step_15 a b h
  · exact seven_step_16 a b h
  · exact seven_step_17 a b h
  · exact seven_step_18 a b h
  · exact seven_step_19 a b h
  · exact seven_step_20 a b h
  · exact seven_step_21 a b h
  · exact seven_step_22 a b h
  · exact seven_step_23 a b h
  · exact seven_step_24 a b h
  · exact seven_step_25 a b h
  · exact seven_step_26 a b h
  · exact seven_step_27 a b h
  · exact seven_step_28 a b h
  · exact seven_step_29 a b h
  · exact seven_step_30 a b h
  · exact seven_step_31 a b h
  · exact seven_step_32 a b h
  · exact seven_step_33 a b h
  · exact seven_step_34 a b h
  · exact seven_step_35 a b h
  · exact seven_step_36 a b h
  · exact seven_step_37 a b h
  · exact seven_step_38 a b h
  · exact seven_step_39 a b h

def sevenIndependentWitness (k : Fin 40) : Fin 4 → Fin 7 :=
  ![![0,1,2,3],![0,2,3,4],![0,3,4,5],![0,1,4,5],![0,4,5,6],![0,3,4,5],![0,2,4,5],![0,1,5,6],![0,1,2,6],![1,2,3,4],![0,4,5,6],![0,2,5,6],![1,3,4,5],![0,1,5,6],![0,1,4,5],![0,1,5,6],![0,2,4,6],![0,2,3,6],![1,2,5,6],![1,2,3,4],![1,3,4,5],![1,3,4,5],![1,3,4,5],![0,4,5,6],![0,3,5,6],![0,2,5,6],![1,2,5,6],![0,2,3,6],![0,1,5,6],![1,4,5,6],![0,3,4,6],![1,2,5,6],![1,4,5,6],![1,4,5,6],![0,1,2,3],![0,1,2,6],![0,1,5,6],![0,2,4,6],![2,4,5,6],![1,3,5,6]] k

theorem seven_rep_cover : ∀ k : Fin 40,
    k=34 ∨ IndependentFour (sevenIndependentWitness k) (sevenRep k) := by decide

theorem seven_exception_edges :
    sevenRep 34 = sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)] := by rfl

theorem seven_empty : SevenIso id (sevenAdj []) (sevenRep 0) := by decide

theorem sevenEdge_transport (p : Fin 7 → Fin 7)
    (hp : ∀ i j, p i=p j → i=j) (a b u v : Fin 7) :
    sevenEdge (p a) (p b) (p u) (p v)=sevenEdge a b u v := by
  have he (i j : Fin 7) : p i=p j ↔ i=j :=
    ⟨hp i j, fun h => congrArg p h⟩
  simp only [sevenEdge, he, ne_eq]

theorem seven_iso_insert (p q : Fin 7 → Fin 7) (g h k : SevenGraph)
    (hp : SevenIso p g h) (a b : Fin 7)
    (hq : SevenIso q (sevenInsert h a b) k) :
    SevenIso (p ∘ q) (sevenInsert g (p a) (p b)) k := by
  rcases hp with ⟨pi,ps,pe⟩
  rcases hq with ⟨qi,qs,qe⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    exact qi i j (pi _ _ he)
  · intro i
    obtain ⟨j,hj⟩ := ps i
    obtain ⟨l,hl⟩ := qs j
    exact ⟨l, by simp only [Function.comp_apply,hl,hj]⟩
  · intro i j
    simp only [Function.comp_apply,sevenInsert,sevenEdge_transport p pi,pe]
    exact qe i j

/-- The list length is an upper bound; repetitions and loops are harmless. -/
theorem seven_graph_representable (l : List (Fin 7 × Fin 7)) (hl : l.length≤5) :
    ∃ k : Fin 40, ∃ p : Fin 7 → Fin 7,
      sevenLevel k ≤ l.length ∧ SevenIso p (sevenAdj l) (sevenRep k) := by
  induction l with
  | nil => exact ⟨0,id,by decide,seven_empty⟩
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    have hlen : l.length < 5 := by simp only [List.length_cons] at hl; omega
    obtain ⟨k,p,hk,hp⟩ := ih (by omega)
    obtain ⟨a',ha⟩ := hp.2.1 a
    obtain ⟨b',hb⟩ := hp.2.1 b
    have hs := seven_step k a' b' (by omega)
    let w := sevenExtend k (sevenIndex a' b')
    change sevenLevel w.1 ≤ sevenLevel k+1 ∧
      SevenIso w.2 (sevenInsert (sevenRep k) a' b') (sevenRep w.1) at hs
    refine ⟨w.1,p ∘ w.2,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · have hi := seven_iso_insert p w.2 _ _ _ hp a' b' hs.2
      rw [ha,hb] at hi
      exact hi

/-- Exhaustive independent-four reduction for all graphs represented by at
most five unordered edges on seven sites. The only alternative is the
triangle with two disjoint edges; it is given by a full graph isomorphism. -/
theorem independent_four_or_exception (l : List (Fin 7 × Fin 7)) (hl : l.length≤5) :
    (∃ p : Fin 4 → Fin 7, IndependentFour p (sevenAdj l)) ∨
      ∃ p : Fin 7 → Fin 7, SevenIso p (sevenAdj l)
        (sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)]) := by
  obtain ⟨k,p,hk,hp⟩ := seven_graph_representable l hl
  rcases seven_rep_cover k with he | hi
  · subst k
    exact Or.inr ⟨p,by rwa [seven_exception_edges] at hp⟩
  · left
    refine ⟨p ∘ sevenIndependentWitness k,?_,?_⟩
    · intro i j h
      exact hi.1 i j (hp.1 _ _ h)
    · intro i j h
      exact (hp.2.2 _ _).trans (hi.2 i j h)

end Erdos132.Seven

#print axioms Erdos132.Seven.seven_step
#print axioms Erdos132.Seven.seven_rep_cover
#print axioms Erdos132.Seven.seven_exception_edges
#print axioms Erdos132.Seven.sevenEdge_transport
#print axioms Erdos132.Seven.seven_iso_insert
#print axioms Erdos132.Seven.seven_graph_representable
#print axioms Erdos132.Seven.independent_four_or_exception
