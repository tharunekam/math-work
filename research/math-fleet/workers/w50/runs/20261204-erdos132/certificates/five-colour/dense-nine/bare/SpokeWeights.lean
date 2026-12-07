module
prelude
public import Init.Prelude
public section
namespace Erdos132.BareSpokeWeights

@[expose] def one (d : Nat) : Nat :=
  match Nat.beq d 1 with
  | true => 1
  | false => 0

@[expose] def audit (code a b c d e f g weight : Nat) : Bool :=
  let encoded := Nat.add a (Nat.mul 5 (Nat.add b (Nat.mul 5 (Nat.add c (Nat.mul 5 (Nat.add d (Nat.mul 5 (Nat.add e (Nat.mul 5 (Nat.add f (Nat.mul 5 (Nat.add g (Nat.mul 5 (0))))))))))))))
  let count := Nat.add (one a) (Nat.add (one b) (Nat.add (one c) (Nat.add (one d) (Nat.add (one e) (Nat.add (one f) (Nat.add (one g) (0)))))))
  Bool.and (Nat.beq code encoded) (Bool.and (Nat.beq weight count)
    (Bool.or (Nat.beq weight 0) (Bool.or (Nat.beq weight 1) (Nat.beq weight 2))))

@[expose] def cases : Bool :=
  Bool.and (audit 5202 2 0 3 1 3 1 0 2) (Bool.and (audit 5227 2 0 4 1 3 1 0 2) (Bool.and (audit 5827 2 0 3 1 4 1 0 2) (Bool.and (audit 5852 2 0 4 1 4 1 0 2) (Bool.and (audit 11282 2 1 1 0 3 3 0 2) (Bool.and (audit 11907 2 1 1 0 4 3 0 2) (Bool.and (audit 12211 1 2 3 2 4 3 0 1) (Bool.and (audit 14407 2 1 1 0 3 4 0 2) (Bool.and (audit 14736 1 2 4 2 3 4 0 1) (Bool.and (audit 15032 2 1 1 0 4 4 0 2) (Bool.and (audit 16702 2 0 3 3 1 0 1 2) (Bool.and (audit 16727 2 0 4 3 1 0 1 2) (Bool.and (audit 16827 2 0 3 4 1 0 1 2) (Bool.and (audit 16852 2 0 4 4 1 0 1 2) (Bool.and (audit 25642 2 3 0 0 1 3 1 2) (Bool.and (audit 25647 2 4 0 0 1 3 1 2) (Bool.and (audit 26122 2 4 4 3 1 3 1 2) (Bool.and (audit 26242 2 3 4 4 1 3 1 2) (Bool.and (audit 28767 2 3 0 0 1 4 1 2) (Bool.and (audit 28772 2 4 0 0 1 4 1 2) (Bool.and (audit 29222 2 4 3 3 1 4 1 2) (Bool.and (audit 29342 2 3 3 4 1 4 1 2) (Bool.and (audit 39851 1 0 4 3 3 2 2 1) (Bool.and (audit 40576 1 0 3 4 4 2 2 1) (Bool.and (audit 43196 1 4 2 0 4 3 2 1) (Bool.and (audit 45691 1 3 2 0 3 4 2 1) (Bool.and (audit 47282 2 1 1 3 0 0 3 2) (Bool.and (audit 47407 2 1 1 4 0 0 3 2) (Bool.and (audit 48711 1 2 3 4 2 0 3 1) (Bool.and (audit 50142 2 3 0 1 0 1 3 2) (Bool.and (audit 50147 2 4 0 1 0 1 3 2) (Bool.and (audit 52122 2 4 4 1 3 1 3 2) (Bool.and (audit 52742 2 3 4 1 4 1 3 2) (Bool.and (audit 53696 1 4 2 4 0 2 3 1) (Bool.and (audit 57771 1 4 0 2 2 3 3 1) (Bool.and (audit 61782 2 1 1 4 3 4 3 2) (Bool.and (audit 62282 2 1 1 3 4 4 3 2) (Bool.and (audit 62907 2 1 1 3 0 0 4 2) (Bool.and (audit 63032 2 1 1 4 0 0 4 2) (Bool.and (audit 64236 1 2 4 3 2 0 4 1) (Bool.and (audit 65767 2 3 0 1 0 1 4 2) (Bool.and (audit 65772 2 4 0 1 0 1 4 2) (Bool.and (audit 67722 2 4 3 1 3 1 4 2) (Bool.and (audit 68342 2 3 3 1 4 1 4 2) (Bool.and (audit 69191 1 3 2 3 0 2 4 1) (Bool.and (audit 74282 2 1 1 4 3 3 4 2) (Bool.and (audit 74782 2 1 1 3 4 3 4 2) (Bool.and (audit 76516 1 3 0 2 2 4 4 1) (true))))))))))))))))))))))))))))))))))))))))))))))))

theorem every_spoke : Eq cases true := rfl

inductive Weight where | none | single | double
@[expose] def val : Weight → Nat
  | .none => 0
  | .single => 1
  | .double => 2
@[expose] def edge : Bool → Nat
  | false => 0
  | true => 1

/-- Three old pairs plus two spokes and the final new pair never reach ten. -/
theorem maximum (a b : Weight) (e : Bool) :
    Eq (Nat.ble (Nat.add (Nat.add (Nat.add 3 (val a)) (val b)) (edge e)) 8) true :=
  match a,b,e with
  | .none, .none, false => rfl
  | .none, .none, true => rfl
  | .none, .single, false => rfl
  | .none, .single, true => rfl
  | .none, .double, false => rfl
  | .none, .double, true => rfl
  | .single, .none, false => rfl
  | .single, .none, true => rfl
  | .single, .single, false => rfl
  | .single, .single, true => rfl
  | .single, .double, false => rfl
  | .single, .double, true => rfl
  | .double, .none, false => rfl
  | .double, .none, true => rfl
  | .double, .single, false => rfl
  | .double, .single, true => rfl
  | .double, .double, false => rfl
  | .double, .double, true => rfl

end Erdos132.BareSpokeWeights
#print axioms Erdos132.BareSpokeWeights.every_spoke
#print axioms Erdos132.BareSpokeWeights.maximum
