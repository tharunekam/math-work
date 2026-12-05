prelude
import C00PrimitiveGuard

namespace VegaCycleTubes
noncomputable section
abbrev both := VegaC00Primitive.both
abbrev every := VegaC00Primitive.every
abbrev sum := VegaC00Primitive.tabulateSum
abbrev bit := VegaC00Primitive.bit
abbrev choose := VegaC00Primitive.choose

structure Span where
  lo : Nat
  hi : Nat
  target : Nat
  full : Nat
  pivot : Nat

def numerator : Nat → Nat | 0 => 0 | 4 => 1 | _ => 13
def denominator : Nat → Nat | 0 => 1 | 1 => 38 | 2 => 28 | 3 => 18 | _ => 1

/-- Sum of a vector over the original graph neighborhood of i. -/
def neighborSum (i : Nat) (g : Nat → Nat) : Nat :=
  match i with
  | 0 => (Nat.add (g 2) (Nat.add (g 3) (Nat.add (g 5) (Nat.add (g 8) 0))))
  | 1 => (Nat.add (g 3) (Nat.add (g 4) (Nat.add (g 5) (Nat.add (g 8) 0))))
  | 2 => (Nat.add (g 0) (Nat.add (g 4) (Nat.add (g 6) (Nat.add (g 9) 0))))
  | 3 => (Nat.add (g 0) (Nat.add (g 1) (Nat.add (g 6) (Nat.add (g 9) 0))))
  | 4 => (Nat.add (g 1) (Nat.add (g 2) (Nat.add (g 7) (Nat.add (g 10) 0))))
  | 5 => (Nat.add (g 0) (Nat.add (g 1) (Nat.add (g 6) (Nat.add (g 10) (Nat.add (g 11) 0)))))
  | 6 => (Nat.add (g 2) (Nat.add (g 3) (Nat.add (g 5) (Nat.add (g 7) (Nat.add (g 12) 0)))))
  | 7 => (Nat.add (g 4) (Nat.add (g 6) (Nat.add (g 8) (Nat.add (g 11) 0))))
  | 8 => (Nat.add (g 0) (Nat.add (g 1) (Nat.add (g 7) (Nat.add (g 9) (Nat.add (g 12) 0)))))
  | 9 => (Nat.add (g 2) (Nat.add (g 3) (Nat.add (g 8) (Nat.add (g 10) (Nat.add (g 11) 0)))))
  | 10 => (Nat.add (g 4) (Nat.add (g 5) (Nat.add (g 9) (Nat.add (g 12) 0))))
  | 11 => (Nat.add (g 5) (Nat.add (g 7) (Nat.add (g 9) (Nat.add (g 12) 0))))
  | 12 => (Nat.add (g 6) (Nat.add (g 8) (Nat.add (g 10) (Nat.add (g 11) 0))))
  | _ => 0

def sparseMixed (f g : Nat → Nat) : Nat :=
  sum 13 (fun i => Nat.mul (f i) (neighborSum i g))

theorem original_basis : Eq (every 13 (fun i => every 13 (fun j =>
    Nat.beq (neighborSum i (fun k => choose (Nat.beq k j) 1))
      (choose (VegaC00Primitive.edge i j) 1)))) true := rfl

def cap (mask atSlot i : Nat) : Nat :=
  let p := numerator atSlot
  let q := denominator atSlot
  match bit mask i with
  | true => Nat.sub (Nat.mul 26 q) (Nat.mul 16 p)
  | false => Nat.mul 10 p

def half (mask atSlot : Nat) (x : Span) : Nat → Nat :=
  let c := cap mask atSlot
  let fullMass := sum 13 (fun i => choose (bit x.full i) (c i))
  let residual := Nat.sub (Nat.mul 65 (denominator atSlot)) fullMass
  fun i => match Nat.beq i x.pivot with
    | true => residual
    | false => choose (bit x.full i) (c i)

def fits (mask atSlot : Nat) (f : Nat → Nat) : Bool :=
  let c := cap mask atSlot
  let q := denominator atSlot
  both (Nat.beq (sum 13 c) (Nat.mul 130 q)) (both (Nat.beq (sum 13 f) (Nat.mul 65 q))
    (every 13 (fun i => Nat.ble (f i) (c i))))

/-- After clearing the denominators, the ordered mixed product evaluates exactly
twice the claimed unordered polynomial's polarized form. -/
def matches (target left right value : Nat) : Bool :=
  let q := Nat.mul (denominator left) (denominator right)
  let p := Nat.mul (numerator left) (numerator right)
  let m := Nat.add (Nat.mul (numerator left) (denominator right))
                   (Nat.mul (numerator right) (denominator left))
  match target with
  | 0 => Nat.beq (Nat.add value (Nat.mul 416 m)) (Nat.add (Nat.mul 676 q) (Nat.mul 656 p))
  | 1 => Nat.beq value (Nat.add (Nat.mul 260 m) (Nat.mul 80 p))
  | 2 => Nat.beq (Nat.add value (Nat.mul 286 m)) (Nat.add (Nat.mul 676 q) (Nat.mul 496 p))
  | 3 => Nat.beq (Nat.add value (Nat.mul 676 m)) (Nat.add (Nat.mul 676 q) (Nat.mul 1176 p))
  | 4 => Nat.beq (Nat.add value (Nat.mul 280 p)) (Nat.mul 390 m)
  | _ => false

def side (x : Span) : Bool :=
  match x.target with
  | 0 => Nat.ble x.hi 3
  | 1 => Nat.ble 3 x.lo
  | 2 => true
  | 3 => Nat.ble x.hi 2
  | 4 => both (Nat.ble 2 x.lo) (Nat.ble x.hi 3)
  | _ => false

def valid (mask : Nat) (x : Span) : Bool :=
  let a := half mask x.lo x
  let b := half mask x.hi x
  both (Nat.ble (Nat.succ x.lo) x.hi) (both (Nat.ble x.hi 4) (both (side x)
    (both (Nat.ble x.pivot 12) (both (VegaC00Primitive.no (bit x.full x.pivot))
    (both (fits mask x.lo a) (both (fits mask x.hi b)
    (both (matches x.target x.lo x.lo (sparseMixed a a))
    (both (matches x.target x.lo x.hi (sparseMixed a b))
    (both (matches x.target x.hi x.lo (sparseMixed b a))
          (matches x.target x.hi x.hi (sparseMixed b b)))))))))))

def chain (mask start : Nat) : List Span → Bool
  | .nil => Nat.beq start 4
  | .cons x rest => both (Nat.beq x.lo start) (both (valid mask x) (chain mask x.hi rest))

def allSchedules : List (Prod Nat (List Span)) → Bool
  | .nil => true
  | .cons x xs => both (chain x.fst 0 x.snd) (allSchedules xs)

theorem both_of_true {a b : Bool} (x : Eq a true) (y : Eq b true) : Eq (both a b) true :=
  Eq.trans (congrArg (fun z => both z b) x) y

end
end VegaCycleTubes
#print axioms VegaCycleTubes.original_basis
