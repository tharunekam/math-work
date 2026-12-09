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
def listed : List Nat := List.cons (AlspachOracle.keyCode 0 0 56 6) (List.cons (AlspachOracle.keyCode 0 0 55 11) (List.cons (AlspachOracle.keyCode 0 0 54 16) (List.cons (AlspachOracle.keyCode 0 0 53 21) (List.cons (AlspachOracle.keyCode 0 1 55 7) (List.cons (AlspachOracle.keyCode 0 1 54 12) (List.cons (AlspachOracle.keyCode 0 1 53 17) (List.cons (AlspachOracle.keyCode 0 2 54 8) (List.cons (AlspachOracle.keyCode 0 2 53 13) (List.cons (AlspachOracle.keyCode 0 2 52 18) (List.cons (AlspachOracle.keyCode 0 3 53 9) (List.cons (AlspachOracle.keyCode 0 3 52 14) (List.cons (AlspachOracle.keyCode 0 3 51 19) (List.cons (AlspachOracle.keyCode 0 4 54 0) (List.cons (AlspachOracle.keyCode 0 4 52 10) (List.cons (AlspachOracle.keyCode 0 4 51 15) (List.cons (AlspachOracle.keyCode 0 4 50 20) (List.cons (AlspachOracle.keyCode 0 5 52 6) (List.cons (AlspachOracle.keyCode 0 5 51 11) (List.cons (AlspachOracle.keyCode 0 5 50 16) (List.cons (AlspachOracle.keyCode 0 5 49 21) (List.cons (AlspachOracle.keyCode 0 6 51 7) (List.cons (AlspachOracle.keyCode 0 6 50 12) (List.cons (AlspachOracle.keyCode 0 6 49 17) (List.cons (AlspachOracle.keyCode 0 7 50 8) (List.cons (AlspachOracle.keyCode 0 7 49 13) (List.cons (AlspachOracle.keyCode 0 7 48 18) (List.cons (AlspachOracle.keyCode 0 8 49 9) (List.cons (AlspachOracle.keyCode 0 8 48 14) (List.cons (AlspachOracle.keyCode 0 8 47 19) (List.cons (AlspachOracle.keyCode 0 9 50 0) (List.cons (AlspachOracle.keyCode 0 9 48 10) (List.cons (AlspachOracle.keyCode 0 9 47 15) (List.cons (AlspachOracle.keyCode 0 9 46 20) (List.cons (AlspachOracle.keyCode 0 10 48 6) (List.cons (AlspachOracle.keyCode 0 10 47 11) (List.cons (AlspachOracle.keyCode 0 10 46 16) (List.cons (AlspachOracle.keyCode 0 10 45 21) (List.cons (AlspachOracle.keyCode 1 0 55 8) (List.cons (AlspachOracle.keyCode 1 0 54 13) (List.cons (AlspachOracle.keyCode 1 0 53 18) (List.cons (AlspachOracle.keyCode 1 1 54 9) (List.cons (AlspachOracle.keyCode 1 1 53 14) (List.cons (AlspachOracle.keyCode 1 1 52 19) (List.cons (AlspachOracle.keyCode 1 2 55 0) (List.cons (AlspachOracle.keyCode 1 2 53 10) (List.cons (AlspachOracle.keyCode 1 2 52 15) (List.cons (AlspachOracle.keyCode 1 2 51 20) (List.cons (AlspachOracle.keyCode 1 3 53 6) (List.cons (AlspachOracle.keyCode 1 3 52 11) (List.cons (AlspachOracle.keyCode 1 3 51 16) (List.cons (AlspachOracle.keyCode 1 3 50 21) (List.cons (AlspachOracle.keyCode 1 4 52 7) (List.cons (AlspachOracle.keyCode 1 4 51 12) (List.cons (AlspachOracle.keyCode 1 4 50 17) (List.cons (AlspachOracle.keyCode 1 5 51 8) (List.cons (AlspachOracle.keyCode 1 5 50 13) (List.cons (AlspachOracle.keyCode 1 5 49 18) (List.cons (AlspachOracle.keyCode 1 6 50 9) (List.cons (AlspachOracle.keyCode 1 6 49 14) (List.cons (AlspachOracle.keyCode 1 6 48 19) (List.cons (AlspachOracle.keyCode 1 7 51 0) (List.cons (AlspachOracle.keyCode 1 7 49 10) (List.cons (AlspachOracle.keyCode 1 7 48 15) (List.cons (AlspachOracle.keyCode 1 7 47 20) (List.cons (AlspachOracle.keyCode 1 8 49 6) (List.cons (AlspachOracle.keyCode 1 8 48 11) (List.cons (AlspachOracle.keyCode 1 8 47 16) (List.cons (AlspachOracle.keyCode 1 8 46 21) (List.cons (AlspachOracle.keyCode 1 9 48 7) (List.cons (AlspachOracle.keyCode 1 9 47 12) (List.cons (AlspachOracle.keyCode 1 9 46 17) (List.cons (AlspachOracle.keyCode 1 10 47 8) (List.cons (AlspachOracle.keyCode 1 10 46 13) (List.cons (AlspachOracle.keyCode 1 10 45 18) (List.cons (AlspachOracle.keyCode 2 0 56 0) (List.cons (AlspachOracle.keyCode 2 0 54 10) (List.cons (AlspachOracle.keyCode 2 0 53 15) (List.cons (AlspachOracle.keyCode 2 0 52 20) (List.cons (AlspachOracle.keyCode 2 1 54 6) (List.cons (AlspachOracle.keyCode 2 1 53 11) (List.cons (AlspachOracle.keyCode 2 1 52 16) (List.cons (AlspachOracle.keyCode 2 1 51 21) (List.cons (AlspachOracle.keyCode 2 2 53 7) (List.cons (AlspachOracle.keyCode 2 2 52 12) (List.cons (AlspachOracle.keyCode 2 2 51 17) (List.cons (AlspachOracle.keyCode 2 3 52 8) (List.cons (AlspachOracle.keyCode 2 3 51 13) (List.cons (AlspachOracle.keyCode 2 3 50 18) (List.cons (AlspachOracle.keyCode 2 4 51 9) (List.cons (AlspachOracle.keyCode 2 4 50 14) (List.cons (AlspachOracle.keyCode 2 4 49 19) (List.cons (AlspachOracle.keyCode 2 5 52 0) (List.cons (AlspachOracle.keyCode 2 5 50 10) (List.cons (AlspachOracle.keyCode 2 5 49 15) (List.cons (AlspachOracle.keyCode 2 5 48 20) (List.cons (AlspachOracle.keyCode 2 6 50 6) (List.cons (AlspachOracle.keyCode 2 6 49 11) (List.cons (AlspachOracle.keyCode 2 6 48 16) (List.cons (AlspachOracle.keyCode 2 6 47 21) (List.cons (AlspachOracle.keyCode 2 7 49 7) (List.cons (AlspachOracle.keyCode 2 7 48 12) (List.cons (AlspachOracle.keyCode 2 7 47 17) (List.cons (AlspachOracle.keyCode 2 8 48 8) (List.cons (AlspachOracle.keyCode 2 8 47 13) (List.cons (AlspachOracle.keyCode 2 8 46 18) (List.cons (AlspachOracle.keyCode 2 9 47 9) (List.cons (AlspachOracle.keyCode 2 9 46 14) (List.cons (AlspachOracle.keyCode 2 9 45 19) (List.cons (AlspachOracle.keyCode 2 10 48 0) (List.cons (AlspachOracle.keyCode 2 10 46 10) (List.cons (AlspachOracle.keyCode 2 10 45 15) (List.cons (AlspachOracle.keyCode 2 10 44 20) (List.cons (AlspachOracle.keyCode 3 0 54 7) (List.cons (AlspachOracle.keyCode 3 0 53 12) (List.cons (AlspachOracle.keyCode 3 0 52 17) (List.cons (AlspachOracle.keyCode 3 1 53 8) (List.cons (AlspachOracle.keyCode 3 1 52 13) (List.cons (AlspachOracle.keyCode 3 1 51 18) (List.cons (AlspachOracle.keyCode 3 2 52 9) (List.cons (AlspachOracle.keyCode 3 2 51 14) (List.cons (AlspachOracle.keyCode 3 2 50 19) (List.cons (AlspachOracle.keyCode 3 3 53 0) (List.cons (AlspachOracle.keyCode 3 3 51 10) (List.cons (AlspachOracle.keyCode 3 3 50 15) (List.cons (AlspachOracle.keyCode 3 3 49 20) (List.cons (AlspachOracle.keyCode 3 4 51 6) (List.cons (AlspachOracle.keyCode 3 4 50 11) (List.cons (AlspachOracle.keyCode 3 4 49 16) (List.cons (AlspachOracle.keyCode 3 4 48 21) (List.cons (AlspachOracle.keyCode 3 5 50 7) (List.cons (AlspachOracle.keyCode 3 5 49 12) (List.cons (AlspachOracle.keyCode 3 5 48 17) (List.cons (AlspachOracle.keyCode 3 6 49 8) (List.cons (AlspachOracle.keyCode 3 6 48 13) (List.cons (AlspachOracle.keyCode 3 6 47 18) (List.cons (AlspachOracle.keyCode 3 7 48 9) (List.cons (AlspachOracle.keyCode 3 7 47 14) (List.cons (AlspachOracle.keyCode 3 7 46 19) (List.cons (AlspachOracle.keyCode 3 8 49 0) (List.cons (AlspachOracle.keyCode 3 8 47 10) (List.cons (AlspachOracle.keyCode 3 8 46 15) (List.cons (AlspachOracle.keyCode 3 8 45 20) (List.cons (AlspachOracle.keyCode 3 9 47 6) (List.cons (AlspachOracle.keyCode 3 9 46 11) (List.cons (AlspachOracle.keyCode 3 9 45 16) (List.cons (AlspachOracle.keyCode 3 9 44 21) (List.cons (AlspachOracle.keyCode 3 10 46 7) (List.cons (AlspachOracle.keyCode 3 10 45 12) (List.cons (AlspachOracle.keyCode 3 10 44 17) (List.cons (AlspachOracle.keyCode 4 0 53 9) (List.cons (AlspachOracle.keyCode 4 0 52 14) (List.cons (AlspachOracle.keyCode 4 0 51 19) (List.cons (AlspachOracle.keyCode 4 1 54 0) (List.cons (AlspachOracle.keyCode 4 1 52 10) (List.cons (AlspachOracle.keyCode 4 1 51 15) (List.cons (AlspachOracle.keyCode 4 1 50 20) (List.cons (AlspachOracle.keyCode 4 2 52 6) (List.cons (AlspachOracle.keyCode 4 2 51 11) (List.cons (AlspachOracle.keyCode 4 2 50 16) (List.cons (AlspachOracle.keyCode 4 2 49 21) (List.cons (AlspachOracle.keyCode 4 3 51 7) (List.cons (AlspachOracle.keyCode 4 3 50 12) (List.cons (AlspachOracle.keyCode 4 3 49 17) (List.cons (AlspachOracle.keyCode 4 4 50 8) (List.cons (AlspachOracle.keyCode 4 4 49 13) (List.cons (AlspachOracle.keyCode 4 4 48 18) (List.cons (AlspachOracle.keyCode 4 5 49 9) (List.cons (AlspachOracle.keyCode 4 5 48 14) (List.cons (AlspachOracle.keyCode 4 5 47 19) (List.cons (AlspachOracle.keyCode 4 6 50 0) (List.cons (AlspachOracle.keyCode 4 6 48 10) (List.cons (AlspachOracle.keyCode 4 6 47 15) (List.cons (AlspachOracle.keyCode 4 6 46 20) (List.cons (AlspachOracle.keyCode 4 7 48 6) (List.cons (AlspachOracle.keyCode 4 7 47 11) (List.cons (AlspachOracle.keyCode 4 7 46 16) (List.cons (AlspachOracle.keyCode 4 7 45 21) (List.cons (AlspachOracle.keyCode 4 8 47 7) (List.cons (AlspachOracle.keyCode 4 8 46 12) (List.cons (AlspachOracle.keyCode 4 8 45 17) (List.cons (AlspachOracle.keyCode 4 9 46 8) (List.cons (AlspachOracle.keyCode 4 9 45 13) (List.cons (AlspachOracle.keyCode 4 9 44 18) (List.cons (AlspachOracle.keyCode 4 10 45 9) (List.cons (AlspachOracle.keyCode 4 10 44 14) (List.cons (AlspachOracle.keyCode 4 10 43 19) (List.cons (AlspachOracle.keyCode 5 0 53 6) (List.cons (AlspachOracle.keyCode 5 0 52 11) (List.cons (AlspachOracle.keyCode 5 0 51 16) (List.cons (AlspachOracle.keyCode 5 0 50 21) (List.cons (AlspachOracle.keyCode 5 1 52 7) (List.cons (AlspachOracle.keyCode 5 1 51 12) (List.cons (AlspachOracle.keyCode 5 1 50 17) (List.cons (AlspachOracle.keyCode 5 2 51 8) (List.cons (AlspachOracle.keyCode 5 2 50 13) (List.cons (AlspachOracle.keyCode 5 2 49 18) (List.cons (AlspachOracle.keyCode 5 3 50 9) (List.cons (AlspachOracle.keyCode 5 3 49 14) (List.cons (AlspachOracle.keyCode 5 3 48 19) (List.cons (AlspachOracle.keyCode 5 4 51 0) (List.cons (AlspachOracle.keyCode 5 4 49 10) (List.cons (AlspachOracle.keyCode 5 4 48 15) (List.cons (AlspachOracle.keyCode 5 4 47 20) (List.cons (AlspachOracle.keyCode 5 5 49 6) (List.cons (AlspachOracle.keyCode 5 5 48 11) (List.cons (AlspachOracle.keyCode 5 5 47 16) (List.cons (AlspachOracle.keyCode 5 5 46 21) (List.cons (AlspachOracle.keyCode 5 6 48 7) (List.cons (AlspachOracle.keyCode 5 6 47 12) (List.cons (AlspachOracle.keyCode 5 6 46 17) (List.cons (AlspachOracle.keyCode 5 7 47 8) (List.cons (AlspachOracle.keyCode 5 7 46 13) (List.cons (AlspachOracle.keyCode 5 7 45 18) (List.cons (AlspachOracle.keyCode 5 8 46 9) (List.cons (AlspachOracle.keyCode 5 8 45 14) (List.cons (AlspachOracle.keyCode 5 8 44 19) (List.cons (AlspachOracle.keyCode 5 9 47 0) (List.cons (AlspachOracle.keyCode 5 9 45 10) (List.cons (AlspachOracle.keyCode 5 9 44 15) (List.cons (AlspachOracle.keyCode 5 9 43 20) (List.cons (AlspachOracle.keyCode 5 10 45 6) (List.cons (AlspachOracle.keyCode 5 10 44 11) (List.cons (AlspachOracle.keyCode 5 10 43 16) (List.cons (AlspachOracle.keyCode 5 10 42 21) (List.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem complete_signatures_26 : Eq (AlspachOracle.shapeKeys 26) listed := Eq.refl listed
#print axioms complete_signatures_26
