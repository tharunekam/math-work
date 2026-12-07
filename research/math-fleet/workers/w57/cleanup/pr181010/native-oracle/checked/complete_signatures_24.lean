prelude
import Init.Prelude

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
def listed : List Nat := List.cons (AlspachOracle.keyCode 0 2 45 7) (List.cons (AlspachOracle.keyCode 0 2 44 12) (List.cons (AlspachOracle.keyCode 0 2 43 17) (List.cons (AlspachOracle.keyCode 0 3 44 8) (List.cons (AlspachOracle.keyCode 0 3 43 13) (List.cons (AlspachOracle.keyCode 0 3 42 18) (List.cons (AlspachOracle.keyCode 0 4 43 9) (List.cons (AlspachOracle.keyCode 0 4 42 14) (List.cons (AlspachOracle.keyCode 0 4 41 19) (List.cons (AlspachOracle.keyCode 0 5 44 0) (List.cons (AlspachOracle.keyCode 0 5 42 10) (List.cons (AlspachOracle.keyCode 0 5 41 15) (List.cons (AlspachOracle.keyCode 0 6 42 6) (List.cons (AlspachOracle.keyCode 0 6 41 11) (List.cons (AlspachOracle.keyCode 0 6 40 16) (List.cons (AlspachOracle.keyCode 0 7 41 7) (List.cons (AlspachOracle.keyCode 0 7 40 12) (List.cons (AlspachOracle.keyCode 0 7 39 17) (List.cons (AlspachOracle.keyCode 0 8 40 8) (List.cons (AlspachOracle.keyCode 0 8 39 13) (List.cons (AlspachOracle.keyCode 0 8 38 18) (List.cons (AlspachOracle.keyCode 0 9 39 9) (List.cons (AlspachOracle.keyCode 0 9 38 14) (List.cons (AlspachOracle.keyCode 0 9 37 19) (List.cons (AlspachOracle.keyCode 1 2 44 9) (List.cons (AlspachOracle.keyCode 1 2 43 14) (List.cons (AlspachOracle.keyCode 1 2 42 19) (List.cons (AlspachOracle.keyCode 1 3 45 0) (List.cons (AlspachOracle.keyCode 1 3 43 10) (List.cons (AlspachOracle.keyCode 1 3 42 15) (List.cons (AlspachOracle.keyCode 1 4 43 6) (List.cons (AlspachOracle.keyCode 1 4 42 11) (List.cons (AlspachOracle.keyCode 1 4 41 16) (List.cons (AlspachOracle.keyCode 1 5 42 7) (List.cons (AlspachOracle.keyCode 1 5 41 12) (List.cons (AlspachOracle.keyCode 1 5 40 17) (List.cons (AlspachOracle.keyCode 1 6 41 8) (List.cons (AlspachOracle.keyCode 1 6 40 13) (List.cons (AlspachOracle.keyCode 1 6 39 18) (List.cons (AlspachOracle.keyCode 1 7 40 9) (List.cons (AlspachOracle.keyCode 1 7 39 14) (List.cons (AlspachOracle.keyCode 1 7 38 19) (List.cons (AlspachOracle.keyCode 1 8 41 0) (List.cons (AlspachOracle.keyCode 1 8 39 10) (List.cons (AlspachOracle.keyCode 1 8 38 15) (List.cons (AlspachOracle.keyCode 1 9 39 6) (List.cons (AlspachOracle.keyCode 1 9 38 11) (List.cons (AlspachOracle.keyCode 1 9 37 16) (List.cons (AlspachOracle.keyCode 2 2 44 6) (List.cons (AlspachOracle.keyCode 2 2 43 11) (List.cons (AlspachOracle.keyCode 2 2 42 16) (List.cons (AlspachOracle.keyCode 2 3 43 7) (List.cons (AlspachOracle.keyCode 2 3 42 12) (List.cons (AlspachOracle.keyCode 2 3 41 17) (List.cons (AlspachOracle.keyCode 2 4 42 8) (List.cons (AlspachOracle.keyCode 2 4 41 13) (List.cons (AlspachOracle.keyCode 2 4 40 18) (List.cons (AlspachOracle.keyCode 2 5 41 9) (List.cons (AlspachOracle.keyCode 2 5 40 14) (List.cons (AlspachOracle.keyCode 2 5 39 19) (List.cons (AlspachOracle.keyCode 2 6 42 0) (List.cons (AlspachOracle.keyCode 2 6 40 10) (List.cons (AlspachOracle.keyCode 2 6 39 15) (List.cons (AlspachOracle.keyCode 2 7 40 6) (List.cons (AlspachOracle.keyCode 2 7 39 11) (List.cons (AlspachOracle.keyCode 2 7 38 16) (List.cons (AlspachOracle.keyCode 2 8 39 7) (List.cons (AlspachOracle.keyCode 2 8 38 12) (List.cons (AlspachOracle.keyCode 2 8 37 17) (List.cons (AlspachOracle.keyCode 2 9 38 8) (List.cons (AlspachOracle.keyCode 2 9 37 13) (List.cons (AlspachOracle.keyCode 2 9 36 18) (List.cons (AlspachOracle.keyCode 3 2 43 8) (List.cons (AlspachOracle.keyCode 3 2 42 13) (List.cons (AlspachOracle.keyCode 3 2 41 18) (List.cons (AlspachOracle.keyCode 3 3 42 9) (List.cons (AlspachOracle.keyCode 3 3 41 14) (List.cons (AlspachOracle.keyCode 3 3 40 19) (List.cons (AlspachOracle.keyCode 3 4 43 0) (List.cons (AlspachOracle.keyCode 3 4 41 10) (List.cons (AlspachOracle.keyCode 3 4 40 15) (List.cons (AlspachOracle.keyCode 3 5 41 6) (List.cons (AlspachOracle.keyCode 3 5 40 11) (List.cons (AlspachOracle.keyCode 3 5 39 16) (List.cons (AlspachOracle.keyCode 3 6 40 7) (List.cons (AlspachOracle.keyCode 3 6 39 12) (List.cons (AlspachOracle.keyCode 3 6 38 17) (List.cons (AlspachOracle.keyCode 3 7 39 8) (List.cons (AlspachOracle.keyCode 3 7 38 13) (List.cons (AlspachOracle.keyCode 3 7 37 18) (List.cons (AlspachOracle.keyCode 3 8 38 9) (List.cons (AlspachOracle.keyCode 3 8 37 14) (List.cons (AlspachOracle.keyCode 3 8 36 19) (List.cons (AlspachOracle.keyCode 3 9 39 0) (List.cons (AlspachOracle.keyCode 3 9 37 10) (List.cons (AlspachOracle.keyCode 3 9 36 15) (List.cons (AlspachOracle.keyCode 4 2 44 0) (List.cons (AlspachOracle.keyCode 4 2 42 10) (List.cons (AlspachOracle.keyCode 4 2 41 15) (List.cons (AlspachOracle.keyCode 4 3 42 6) (List.cons (AlspachOracle.keyCode 4 3 41 11) (List.cons (AlspachOracle.keyCode 4 3 40 16) (List.cons (AlspachOracle.keyCode 4 4 41 7) (List.cons (AlspachOracle.keyCode 4 4 40 12) (List.cons (AlspachOracle.keyCode 4 4 39 17) (List.cons (AlspachOracle.keyCode 4 5 40 8) (List.cons (AlspachOracle.keyCode 4 5 39 13) (List.cons (AlspachOracle.keyCode 4 5 38 18) (List.cons (AlspachOracle.keyCode 4 6 39 9) (List.cons (AlspachOracle.keyCode 4 6 38 14) (List.cons (AlspachOracle.keyCode 4 6 37 19) (List.cons (AlspachOracle.keyCode 4 7 40 0) (List.cons (AlspachOracle.keyCode 4 7 38 10) (List.cons (AlspachOracle.keyCode 4 7 37 15) (List.cons (AlspachOracle.keyCode 4 8 38 6) (List.cons (AlspachOracle.keyCode 4 8 37 11) (List.cons (AlspachOracle.keyCode 4 8 36 16) (List.cons (AlspachOracle.keyCode 4 9 37 7) (List.cons (AlspachOracle.keyCode 4 9 36 12) (List.cons (AlspachOracle.keyCode 4 9 35 17) (List.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem complete_signatures_24 : Eq (AlspachOracle.shapeKeys 24) listed := Eq.refl listed
#print axioms complete_signatures_24
