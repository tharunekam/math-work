import PureNumericDefault

namespace WitegDecodedTransport
open WitegForest

def packed (cell : Nat) : Nat × Nat :=
  (cell % 128, WitegNumericInstructions.expand (cell >>> 7))

def runDecoded (mode : Mode) (w : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (cut, code) => WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode (2 ^ cut) code

theorem test_eq {α : Type} (decode : α → Option (Nat × Nat)) (mode : Mode)
    (w cell : Nat) (input : α) (h : decode input = some (packed cell)) :
    WitegNumericInstructions.test mode w cell = runDecoded mode w (decode input) := by
  rw [h]
  rfl

def verifyWith {α : Type} (test : Nat → α → Bool) : List Nat → List α → Bool
  | [], [] => true
  | w :: ws, x :: xs => test w x && verifyWith test ws xs
  | _, _ => false

def Matching {α : Type} (decode : α → Option (Nat × Nat)) : List Nat → List α → Prop
  | [], [] => True
  | c :: cs, x :: xs => decode x = some (packed c) ∧ Matching decode cs xs
  | _, _ => False

theorem verify_eq {α : Type} (decode : α → Option (Nat × Nat)) (mode : Mode)
    (ws cells : List Nat) (inputs : List α) (h : Matching decode cells inputs) :
    WitegNumericInstructions.verify mode ws cells =
      verifyWith (fun w x => runDecoded mode w (decode x)) ws inputs := by
  induction ws generalizing cells inputs with
  | nil =>
    cases cells <;> cases inputs <;> first | rfl | exact False.elim h
  | cons w ws ih =>
    cases cells with
    | nil =>
      cases inputs <;> first | rfl | exact False.elim h
    | cons c cs =>
      cases inputs with
      | nil => exact False.elim h
      | cons x xs =>
        change (_ && _) = (_ && _)
        rw [test_eq decode mode w c x h.1, ih cs xs h.2]

#print axioms test_eq
#print axioms verify_eq
end WitegDecodedTransport
