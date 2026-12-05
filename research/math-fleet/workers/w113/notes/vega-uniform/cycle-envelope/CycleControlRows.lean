prelude
import Init.Prelude

namespace VegaCycleControls
set_option maxRecDepth 32768

/-- Coefficients a,b,c of each endpoint energy have a common offset of 8192.
Subtraction of the corresponding offset target exactly cancels the offset. -/
structure Row where
  piece : Nat
  a : Nat
  b : Nat
  c : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  left : Nat
  middle : Nat
  right : Nat

def both : Bool → Bool → Bool | true, b => b | false, _ => false

def poly (a b c p q : Nat) : Nat :=
  Nat.add (Nat.mul a (Nat.mul q q))
    (Nat.add (Nat.mul b (Nat.mul p q)) (Nat.mul c (Nat.mul p p)))

def twiceMixed (a b c p q r s : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mul 2 a) (Nat.mul q s))
    (Nat.add (Nat.mul b (Nat.add (Nat.mul p s) (Nat.mul r q)))
             (Nat.mul (Nat.mul 2 c) (Nat.mul p r)))

def targetA (x : Row) : Nat :=
  match x.piece with
  | 0 => 8530
  | 1 => 8192
  | 2 => 8530
  | 3 => 8530
  | 4 => 8192
  | _ => 0

def targetB (x : Row) : Nat :=
  match x.piece with
  | 0 => 7776
  | 1 => 8452
  | 2 => 7906
  | 3 => 7516
  | 4 => 8582
  | _ => 0

def targetC (x : Row) : Nat :=
  match x.piece with
  | 0 => 8520
  | 1 => 8232
  | 2 => 8440
  | 3 => 8780
  | 4 => 8052
  | _ => 0

def check (x : Row) : Bool :=
  let a := targetA x
  let b := targetB x
  let c := targetC x
  let side := match x.piece with
    | 0 => Nat.ble (Nat.mul 18 x.r) (Nat.mul 13 x.s)
    | 1 => both (Nat.ble (Nat.mul 13 x.q) (Nat.mul 18 x.p)) (Nat.ble x.r x.s)
    | 2 => Nat.ble x.r x.s
    | 3 => Nat.ble (Nat.mul 28 x.r) (Nat.mul 13 x.s)
    | 4 => both (Nat.ble (Nat.mul 13 x.q) (Nat.mul 28 x.p)) (Nat.ble (Nat.mul 18 x.r) (Nat.mul 13 x.s))
    | _ => false
  let left := Nat.beq (poly x.a x.b x.c x.p x.q) (Nat.add (poly a b c x.p x.q) x.left)
  let mid := Nat.beq (twiceMixed x.a x.b x.c x.p x.q x.r x.s)
    (Nat.add (twiceMixed a b c x.p x.q x.r x.s) x.middle)
  let right := Nat.beq (poly x.a x.b x.c x.r x.s) (Nat.add (poly a b c x.r x.s) x.right)
  both (Nat.ble x.piece 4) (both (Nat.ble 1 x.q) (both (Nat.ble 1 x.s)
    (both (Nat.ble (Nat.mul x.p x.s) (Nat.mul x.r x.q))
    (both side (both left (both mid right))))))

def allRows : List Row → Bool
  | .nil => true
  | .cons x rest => both (check x) (allRows rest)

def allGroups : List (List Row) → Bool
  | .nil => true
  | .cons xs rest => both (allRows xs) (allGroups rest)

def count : List (List Row) → Nat
  | .nil => 0
  | .cons xs rest => Nat.add xs.length (count rest)


theorem both_of_true {a b : Bool} (ha : Eq a true) (hb : Eq b true) : Eq (both a b) true :=
  Eq.trans (congrArg (fun x => both x b) ha) hb

end VegaCycleControls
