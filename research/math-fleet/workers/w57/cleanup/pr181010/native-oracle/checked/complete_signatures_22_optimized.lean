prelude
import Init.Prelude

set_option exponentiation.threshold 1024

namespace AlspachOracle

/-- Enumerate a finite initial interval and add its weights. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | Nat.zero => 0
  | Nat.succ k => Nat.add (sumBelow f k) (f k)

/-- One bit per ordered vertex pair. The graph uses its increasing representative. -/
def bit (i : Nat) : Nat := Nat.pow 2 i

def position (n a b : Nat) : Nat := Nat.add (Nat.mul n a) b

def graphMask (n : Nat) : Nat :=
  sumBelow (fun a => sumBelow (fun b =>
    match Nat.ble (Nat.succ a) b, Nat.beq (Nat.div a 2) (Nat.div b 2) with
    | true, false => bit (position n a b)
    | _, _ => 0) n) n

def present (mask weight : Nat) : Bool := Nat.beq (Nat.mod (Nat.div mask weight) 2) 1

/-- Remove the next undirected edge. A missing edge is illegal or has already been used. -/
def removeEdge (n mask a b : Nat) : Option Nat :=
  let weight := match Nat.ble a b with
    | true => bit (position n a b)
    | false => bit (position n b a)
  match present mask weight with
  | true => Option.some (Nat.sub mask weight)
  | false => Option.none

def vertex (n word : Nat) : Nat := Nat.mod (Nat.mod word 32) n

/-- Consume the specified number of remaining vertices and the final closing edge. -/
def tail (n first : Nat) : Nat → Nat → Nat → Nat → Nat → Option Nat
  | Nat.zero, _, previous, _, edges => removeEdge n edges previous first
  | Nat.succ left, word, previous, seen, edges =>
    let v := vertex n word
    let mark := bit v
    match present seen mark with
    | true => Option.none
    | false =>
      match removeEdge n edges previous v with
      | Option.none => Option.none
      | Option.some remaining => tail n first left (Nat.div word 32) v (Nat.add seen mark) remaining

def cycle (n len word edges : Nat) : Option Nat :=
  match Nat.ble 3 len with
  | false => Option.none
  | true =>
    let first := vertex n word
    tail n first (Nat.sub len 1) (Nat.div word 32) first (bit first) edges

def prependCopies (value : Nat) : Nat → List Nat → List Nat
  | Nat.zero, rest => rest
  | Nat.succ k, rest => List.cons value (prependCopies value k rest)

/-- The prescribed signature consists of triangles, quadrilaterals, pentagons, an
optional exceptional cycle of length k, and a Hamilton cycle. -/
def lengths (n t f p k : Nat) : List Nat :=
  let last := List.cons n List.nil
  let optional := match Nat.beq k 0 with
    | true => last
    | false => List.cons k last
  prependCopies 3 t (prependCopies 4 f (prependCopies 5 p optional))

def walkRows (n : Nat) : List Nat → List Nat → Nat → Bool
  | List.nil, List.nil, edges => Nat.beq edges 0
  | List.cons len ls, List.cons w ws, edges =>
    match cycle n len w edges with
    | Option.none => false
    | Option.some remaining => walkRows n ls ws remaining
  | _, _, _ => false

def valid (n t f p k : Nat) (words : List Nat) : Bool :=
  walkRows n (lengths n t f p k) words (graphMask n)

end AlspachOracle
namespace AlspachOracle

def foldRange (emit : Nat → List Nat → List Nat) : Nat → List Nat → List Nat
  | Nat.zero, rest => rest
  | Nat.succ k, rest => foldRange emit k (emit k rest)

/-- Each field is below 128 on the three orders. -/
def keyCode (t f p k : Nat) : Nat :=
  Nat.add k (Nat.mul 128 (Nat.add p (Nat.mul 128 (Nat.add f (Nat.mul 128 t)))))

def shapeKeys (n : Nat) : List Nat :=
  let budget := Nat.div (Nat.mul n (Nat.sub n 2)) 2
  foldRange (fun t restT =>
    foldRange (fun f restF =>
      foldRange (fun k restK =>
        let base := Nat.add n (Nat.add (Nat.mul 3 t) (Nat.add (Nat.mul 4 f) k))
        let p := Nat.div (Nat.sub budget base) 5
        let kOK := Bool.or (Nat.beq k 0) (Nat.ble 6 k)
        let fOK := Bool.or (Bool.not (Nat.beq n 24)) (Nat.ble 2 f)
        let sumOK := Nat.beq (Nat.add base (Nat.mul 5 p)) budget
        match Bool.and kOK (Bool.and fOK (Bool.and (Nat.ble 3 p) sumOK)) with
        | true => List.cons (keyCode t f p k) restK
        | false => restK) (Nat.sub n 4) restF)
      (Nat.succ (Nat.div (Nat.sub n 6) 2)) restT)
    (Nat.succ (Nat.div (Nat.sub n 10) 3)) List.nil

end AlspachOracle
def listed : List Nat := List.cons (AlspachOracle.keyCode 0 0 38 8) (List.cons (AlspachOracle.keyCode 0 0 37 13) (List.cons (AlspachOracle.keyCode 0 1 37 9) (List.cons (AlspachOracle.keyCode 0 1 36 14) (List.cons (AlspachOracle.keyCode 0 2 38 0) (List.cons (AlspachOracle.keyCode 0 2 36 10) (List.cons (AlspachOracle.keyCode 0 2 35 15) (List.cons (AlspachOracle.keyCode 0 3 36 6) (List.cons (AlspachOracle.keyCode 0 3 35 11) (List.cons (AlspachOracle.keyCode 0 3 34 16) (List.cons (AlspachOracle.keyCode 0 4 35 7) (List.cons (AlspachOracle.keyCode 0 4 34 12) (List.cons (AlspachOracle.keyCode 0 4 33 17) (List.cons (AlspachOracle.keyCode 0 5 34 8) (List.cons (AlspachOracle.keyCode 0 5 33 13) (List.cons (AlspachOracle.keyCode 0 6 33 9) (List.cons (AlspachOracle.keyCode 0 6 32 14) (List.cons (AlspachOracle.keyCode 0 7 34 0) (List.cons (AlspachOracle.keyCode 0 7 32 10) (List.cons (AlspachOracle.keyCode 0 7 31 15) (List.cons (AlspachOracle.keyCode 0 8 32 6) (List.cons (AlspachOracle.keyCode 0 8 31 11) (List.cons (AlspachOracle.keyCode 0 8 30 16) (List.cons (AlspachOracle.keyCode 1 0 39 0) (List.cons (AlspachOracle.keyCode 1 0 37 10) (List.cons (AlspachOracle.keyCode 1 0 36 15) (List.cons (AlspachOracle.keyCode 1 1 37 6) (List.cons (AlspachOracle.keyCode 1 1 36 11) (List.cons (AlspachOracle.keyCode 1 1 35 16) (List.cons (AlspachOracle.keyCode 1 2 36 7) (List.cons (AlspachOracle.keyCode 1 2 35 12) (List.cons (AlspachOracle.keyCode 1 2 34 17) (List.cons (AlspachOracle.keyCode 1 3 35 8) (List.cons (AlspachOracle.keyCode 1 3 34 13) (List.cons (AlspachOracle.keyCode 1 4 34 9) (List.cons (AlspachOracle.keyCode 1 4 33 14) (List.cons (AlspachOracle.keyCode 1 5 35 0) (List.cons (AlspachOracle.keyCode 1 5 33 10) (List.cons (AlspachOracle.keyCode 1 5 32 15) (List.cons (AlspachOracle.keyCode 1 6 33 6) (List.cons (AlspachOracle.keyCode 1 6 32 11) (List.cons (AlspachOracle.keyCode 1 6 31 16) (List.cons (AlspachOracle.keyCode 1 7 32 7) (List.cons (AlspachOracle.keyCode 1 7 31 12) (List.cons (AlspachOracle.keyCode 1 7 30 17) (List.cons (AlspachOracle.keyCode 1 8 31 8) (List.cons (AlspachOracle.keyCode 1 8 30 13) (List.cons (AlspachOracle.keyCode 2 0 37 7) (List.cons (AlspachOracle.keyCode 2 0 36 12) (List.cons (AlspachOracle.keyCode 2 0 35 17) (List.cons (AlspachOracle.keyCode 2 1 36 8) (List.cons (AlspachOracle.keyCode 2 1 35 13) (List.cons (AlspachOracle.keyCode 2 2 35 9) (List.cons (AlspachOracle.keyCode 2 2 34 14) (List.cons (AlspachOracle.keyCode 2 3 36 0) (List.cons (AlspachOracle.keyCode 2 3 34 10) (List.cons (AlspachOracle.keyCode 2 3 33 15) (List.cons (AlspachOracle.keyCode 2 4 34 6) (List.cons (AlspachOracle.keyCode 2 4 33 11) (List.cons (AlspachOracle.keyCode 2 4 32 16) (List.cons (AlspachOracle.keyCode 2 5 33 7) (List.cons (AlspachOracle.keyCode 2 5 32 12) (List.cons (AlspachOracle.keyCode 2 5 31 17) (List.cons (AlspachOracle.keyCode 2 6 32 8) (List.cons (AlspachOracle.keyCode 2 6 31 13) (List.cons (AlspachOracle.keyCode 2 7 31 9) (List.cons (AlspachOracle.keyCode 2 7 30 14) (List.cons (AlspachOracle.keyCode 2 8 32 0) (List.cons (AlspachOracle.keyCode 2 8 30 10) (List.cons (AlspachOracle.keyCode 2 8 29 15) (List.cons (AlspachOracle.keyCode 3 0 36 9) (List.cons (AlspachOracle.keyCode 3 0 35 14) (List.cons (AlspachOracle.keyCode 3 1 37 0) (List.cons (AlspachOracle.keyCode 3 1 35 10) (List.cons (AlspachOracle.keyCode 3 1 34 15) (List.cons (AlspachOracle.keyCode 3 2 35 6) (List.cons (AlspachOracle.keyCode 3 2 34 11) (List.cons (AlspachOracle.keyCode 3 2 33 16) (List.cons (AlspachOracle.keyCode 3 3 34 7) (List.cons (AlspachOracle.keyCode 3 3 33 12) (List.cons (AlspachOracle.keyCode 3 3 32 17) (List.cons (AlspachOracle.keyCode 3 4 33 8) (List.cons (AlspachOracle.keyCode 3 4 32 13) (List.cons (AlspachOracle.keyCode 3 5 32 9) (List.cons (AlspachOracle.keyCode 3 5 31 14) (List.cons (AlspachOracle.keyCode 3 6 33 0) (List.cons (AlspachOracle.keyCode 3 6 31 10) (List.cons (AlspachOracle.keyCode 3 6 30 15) (List.cons (AlspachOracle.keyCode 3 7 31 6) (List.cons (AlspachOracle.keyCode 3 7 30 11) (List.cons (AlspachOracle.keyCode 3 7 29 16) (List.cons (AlspachOracle.keyCode 3 8 30 7) (List.cons (AlspachOracle.keyCode 3 8 29 12) (List.cons (AlspachOracle.keyCode 3 8 28 17) (List.cons (AlspachOracle.keyCode 4 0 36 6) (List.cons (AlspachOracle.keyCode 4 0 35 11) (List.cons (AlspachOracle.keyCode 4 0 34 16) (List.cons (AlspachOracle.keyCode 4 1 35 7) (List.cons (AlspachOracle.keyCode 4 1 34 12) (List.cons (AlspachOracle.keyCode 4 1 33 17) (List.cons (AlspachOracle.keyCode 4 2 34 8) (List.cons (AlspachOracle.keyCode 4 2 33 13) (List.cons (AlspachOracle.keyCode 4 3 33 9) (List.cons (AlspachOracle.keyCode 4 3 32 14) (List.cons (AlspachOracle.keyCode 4 4 34 0) (List.cons (AlspachOracle.keyCode 4 4 32 10) (List.cons (AlspachOracle.keyCode 4 4 31 15) (List.cons (AlspachOracle.keyCode 4 5 32 6) (List.cons (AlspachOracle.keyCode 4 5 31 11) (List.cons (AlspachOracle.keyCode 4 5 30 16) (List.cons (AlspachOracle.keyCode 4 6 31 7) (List.cons (AlspachOracle.keyCode 4 6 30 12) (List.cons (AlspachOracle.keyCode 4 6 29 17) (List.cons (AlspachOracle.keyCode 4 7 30 8) (List.cons (AlspachOracle.keyCode 4 7 29 13) (List.cons (AlspachOracle.keyCode 4 8 29 9) (List.cons (AlspachOracle.keyCode 4 8 28 14) (List.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem complete_signatures_22 : Eq (AlspachOracle.shapeKeys 22) listed := Eq.refl listed
#print axioms complete_signatures_22
