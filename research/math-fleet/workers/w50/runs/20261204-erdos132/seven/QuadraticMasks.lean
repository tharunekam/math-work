import FiveColors

namespace Erdos132.Seven
open Erdos132.FiveColors

/-- Symmetric Boolean adjacency matrix, with edge bits 01,02,03,12,13,23. -/
def fourAdj (a b c d e f : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false,a,b,c], ![a,false,d,e], ![b,d,false,f], ![c,e,f,false]]

/-- An explicit vertex renumbering for each irrational-ratio mask. -/
def quadraticRenumber : Bool → Bool → Bool → Bool → Bool → Bool → (Fin 4 → Fin 4)
  | false, false, false, false, true, true => ![0,1,2,3]
  | false, false, false, true, false, true => ![0,1,3,2]
  | false, false, false, true, true, false => ![0,2,3,1]
  | false, false, true, false, false, true => ![1,0,2,3]
  | false, false, true, false, true, false => ![2,0,1,3]
  | false, false, true, true, false, true => ![0,1,2,3]
  | false, false, true, true, true, false => ![0,2,1,3]
  | false, false, true, true, true, true => ![0,1,2,3]
  | false, true, false, false, false, true => ![1,0,3,2]
  | false, true, false, false, true, true => ![0,1,3,2]
  | false, true, false, true, false, false => ![3,0,1,2]
  | false, true, false, true, true, false => ![0,3,1,2]
  | false, true, false, true, true, true => ![0,1,3,2]
  | false, true, true, false, false, false => ![1,2,3,0]
  | false, true, true, false, true, false => ![1,2,0,3]
  | false, true, true, false, true, true => ![1,0,2,3]
  | false, true, true, true, false, false => ![1,3,0,2]
  | false, true, true, true, false, true => ![1,0,3,2]
  | true, false, false, false, true, false => ![2,0,3,1]
  | true, false, false, false, true, true => ![0,2,3,1]
  | true, false, false, true, false, false => ![3,0,2,1]
  | true, false, false, true, false, true => ![0,3,2,1]
  | true, false, false, true, true, true => ![0,2,3,1]
  | true, false, true, false, false, false => ![2,1,3,0]
  | true, false, true, false, false, true => ![1,2,3,0]
  | true, false, true, false, true, true => ![2,0,1,3]
  | true, false, true, true, false, false => ![2,3,0,1]
  | true, false, true, true, true, false => ![2,0,3,1]
  | true, true, false, false, false, false => ![3,1,2,0]
  | true, true, false, false, false, true => ![1,3,2,0]
  | true, true, false, false, true, false => ![2,3,1,0]
  | true, true, false, true, false, true => ![3,0,1,2]
  | true, true, false, true, true, false => ![3,0,2,1]
  | true, true, true, false, false, true => ![1,2,3,0]
  | true, true, true, false, true, false => ![2,1,3,0]
  | true, true, true, true, false, false => ![3,1,2,0]
  | _, _, _, _, _, _ => ![0,1,2,3]

/-- The relabeling sends *every* entry of the full adjacency matrix to
the claimed representative and is a permutation of the four vertices. -/
def Renumbers (p : Fin 4 → Fin 4) (raw standard : Fin 4 → Fin 4 → Bool) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ ∀ i j, raw (p i) (p j) = standard i j

instance (p : Fin 4 → Fin 4) (raw standard : Fin 4 → Fin 4 → Bool) :
    Decidable (Renumbers p raw standard) := inferInstanceAs (Decidable
      ((∀ i j, p i = p j → i = j) ∧ ∀ i j, raw (p i) (p j) = standard i j))

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-- The two larger edges are 13 and 23, sharing vertex 3. -/
theorem adjacent_pair_mask : ∀ a b c d e f : Bool, shape a b c d e f = .quadratic →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false false true true) := by decide

/-- Here the absent edges 01 and 02 share vertex 0. -/
theorem complement_adjacent_pair_mask : ∀ a b c d e f : Bool, shape a b c d e f = .quadraticB →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true true true) := by decide

/-- The larger edges 03,12,23 form the path 0–3–2–1. -/
theorem four_vertex_path_mask : ∀ a b c d e f : Bool, shape a b c d e f = .other →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true false true) := by decide

end Erdos132.Seven
#print axioms Erdos132.Seven.adjacent_pair_mask
#print axioms Erdos132.Seven.complement_adjacent_pair_mask
#print axioms Erdos132.Seven.four_vertex_path_mask
