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

theorem repeated_vertex : Eq (AlspachOracle.valid 22 0 0 38 8 (List.cons 0 (List.cons 3312260 (List.cons 13636930 (List.cons 22185267 (List.cons 6982257 (List.cons 15869254 (List.cons 11147649 (List.cons 11796977 (List.cons 11618414 (List.cons 19374221 (List.cons 15833365 (List.cons 22040977 (List.cons 21337513 (List.cons 14331976 (List.cons 1160562 (List.cons 22497552 (List.cons 4570338 (List.cons 16351476 (List.cons 8849953 (List.cons 7607489 (List.cons 13076690 (List.cons 12058919 (List.cons 14266602 (List.cons 7450933 (List.cons 1180112 (List.cons 13839982 (List.cons 17367597 (List.cons 7884429 (List.cons 1549780 (List.cons 9971715 (List.cons 1524915 (List.cons 20268615 (List.cons 16060816 (List.cons 12223552 (List.cons 3485876 (List.cons 3711632 (List.cons 5837353 (List.cons 6437040 (List.cons 363633817992 (List.cons 186666089727136441468807941792848 (List.nil)))))))))))))))))))))))))))))))))))))))))) false  := Eq.refl false
#print axioms repeated_vertex

theorem forbidden_matching_edge : Eq (AlspachOracle.valid 22 0 0 38 8 (List.cons 11835424 (List.cons 3312260 (List.cons 13636930 (List.cons 22185267 (List.cons 6982257 (List.cons 15869254 (List.cons 11147649 (List.cons 11796977 (List.cons 11618414 (List.cons 19374221 (List.cons 15833365 (List.cons 22040977 (List.cons 21337513 (List.cons 14331976 (List.cons 1160562 (List.cons 22497552 (List.cons 4570338 (List.cons 16351476 (List.cons 8849953 (List.cons 7607489 (List.cons 13076690 (List.cons 12058919 (List.cons 14266602 (List.cons 7450933 (List.cons 1180112 (List.cons 13839982 (List.cons 17367597 (List.cons 7884429 (List.cons 1549780 (List.cons 9971715 (List.cons 1524915 (List.cons 20268615 (List.cons 16060816 (List.cons 12223552 (List.cons 3485876 (List.cons 3711632 (List.cons 5837353 (List.cons 6437040 (List.cons 363633817992 (List.cons 186666089727136441468807941792848 (List.nil)))))))))))))))))))))))))))))))))))))))))) false  := Eq.refl false
#print axioms forbidden_matching_edge

theorem duplicate_cycle : Eq (AlspachOracle.valid 22 0 0 38 8 (List.cons 11836003 (List.cons 11836003 (List.cons 13636930 (List.cons 22185267 (List.cons 6982257 (List.cons 15869254 (List.cons 11147649 (List.cons 11796977 (List.cons 11618414 (List.cons 19374221 (List.cons 15833365 (List.cons 22040977 (List.cons 21337513 (List.cons 14331976 (List.cons 1160562 (List.cons 22497552 (List.cons 4570338 (List.cons 16351476 (List.cons 8849953 (List.cons 7607489 (List.cons 13076690 (List.cons 12058919 (List.cons 14266602 (List.cons 7450933 (List.cons 1180112 (List.cons 13839982 (List.cons 17367597 (List.cons 7884429 (List.cons 1549780 (List.cons 9971715 (List.cons 1524915 (List.cons 20268615 (List.cons 16060816 (List.cons 12223552 (List.cons 3485876 (List.cons 3711632 (List.cons 5837353 (List.cons 6437040 (List.cons 363633817992 (List.cons 186666089727136441468807941792848 (List.nil)))))))))))))))))))))))))))))))))))))))))) false  := Eq.refl false
#print axioms duplicate_cycle

theorem missing_cycle : Eq (AlspachOracle.valid 22 0 0 38 8 (List.cons 11836003 (List.cons 3312260 (List.cons 13636930 (List.cons 22185267 (List.cons 6982257 (List.cons 15869254 (List.cons 11147649 (List.cons 11796977 (List.cons 11618414 (List.cons 19374221 (List.cons 15833365 (List.cons 22040977 (List.cons 21337513 (List.cons 14331976 (List.cons 1160562 (List.cons 22497552 (List.cons 4570338 (List.cons 16351476 (List.cons 8849953 (List.cons 7607489 (List.cons 13076690 (List.cons 12058919 (List.cons 14266602 (List.cons 7450933 (List.cons 1180112 (List.cons 13839982 (List.cons 17367597 (List.cons 7884429 (List.cons 1549780 (List.cons 9971715 (List.cons 1524915 (List.cons 20268615 (List.cons 16060816 (List.cons 12223552 (List.cons 3485876 (List.cons 3711632 (List.cons 5837353 (List.cons 6437040 (List.cons 363633817992 (List.nil))))))))))))))))))))))))))))))))))))))))) false  := Eq.refl false
#print axioms missing_cycle

theorem extra_cycle : Eq (AlspachOracle.valid 22 0 0 38 8 (List.cons 11836003 (List.cons 3312260 (List.cons 13636930 (List.cons 22185267 (List.cons 6982257 (List.cons 15869254 (List.cons 11147649 (List.cons 11796977 (List.cons 11618414 (List.cons 19374221 (List.cons 15833365 (List.cons 22040977 (List.cons 21337513 (List.cons 14331976 (List.cons 1160562 (List.cons 22497552 (List.cons 4570338 (List.cons 16351476 (List.cons 8849953 (List.cons 7607489 (List.cons 13076690 (List.cons 12058919 (List.cons 14266602 (List.cons 7450933 (List.cons 1180112 (List.cons 13839982 (List.cons 17367597 (List.cons 7884429 (List.cons 1549780 (List.cons 9971715 (List.cons 1524915 (List.cons 20268615 (List.cons 16060816 (List.cons 12223552 (List.cons 3485876 (List.cons 3711632 (List.cons 5837353 (List.cons 6437040 (List.cons 363633817992 (List.cons 186666089727136441468807941792848 (List.cons 186666089727136441468807941792848 (List.nil))))))))))))))))))))))))))))))))))))))))))) false  := Eq.refl false
#print axioms extra_cycle
