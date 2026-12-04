import Mathlib

namespace W40DPLL

structure Stream where
  chunks : List Nat
  buffer : Nat
  available : Nat

def start (chunks : List Nat) : Stream := ⟨chunks, 0, 0⟩

def nextBit (s : Stream) : Bool × Stream :=
  if s.available = 0 then
    match s.chunks with
    | [] => (false, s)
    | n :: ns => (n % 2 == 1, ⟨ns, n / 2, 511⟩)
  else
    (s.buffer % 2 == 1, ⟨s.chunks, s.buffer / 2, s.available - 1⟩)

def readBits : Nat → Stream → Nat × Stream
  | 0, s => (0, s)
  | n + 1, s =>
      if n + 1 ≤ s.available then
        (s.buffer % 2 ^ (n + 1),
          ⟨s.chunks, s.buffer / 2 ^ (n + 1), s.available - (n + 1)⟩)
      else
        let (b, afterBit) := nextBit s
        let (rest, afterRest) := readBits n afterBit
        ((if b then 1 else 0) + 2 * rest, afterRest)

def check {State : Type} (assign : State → Nat → Bool → State)
    (close : State → Option State) : Nat → Stream → State → Option Stream
  | 0, _, _ => none
  | fuel + 1, stream, state =>
      let (branch, afterTag) := nextBit stream
      match close state with
      | none => if branch then none else some afterTag
      | some propagated =>
          if branch then
            let (variable, afterVariable) := readBits 10 afterTag
            match check assign close fuel afterVariable (assign propagated variable true) with
            | none => none
            | some afterLeft =>
                check assign close fuel afterLeft (assign propagated variable false)
          else none

theorem check_sound {State : Type} (assign : State → Nat → Bool → State)
    (close : State → Option State) (v : Nat → Bool) (Models : State → Prop)
    (assign_sound : ∀ s i b, Models s → v i = b → Models (assign s i b))
    (close_sound : ∀ s, Models s → ∃ t, close s = some t ∧ Models t) :
    ∀ fuel stream state rest,
      check assign close fuel stream state = some rest → Models state → False := by
  intro fuel
  induction fuel with
  | zero =>
      intro stream state rest checked modeled
      simp [check] at checked
  | succ fuel inductionHypothesis =>
      intro stream state rest checked modeled
      obtain ⟨propagated, propagationResult, propagatedModel⟩ := close_sound state modeled
      cases bitResult : nextBit stream with
      | mk branch afterTag =>
          cases branch with
          | false =>
              simp [check, bitResult, propagationResult] at checked
          | true =>
              cases variableResult : readBits 10 afterTag with
              | mk variable afterVariable =>
                  cases leftResult :
                      check assign close fuel afterVariable (assign propagated variable true) with
                  | none =>
                      simp [check, bitResult, propagationResult, variableResult, leftResult] at checked
                  | some afterLeft =>
                      have rightResult :
                          check assign close fuel afterLeft (assign propagated variable false) =
                            some rest := by
                        simpa [check, bitResult, propagationResult, variableResult, leftResult]
                          using checked
                      cases valueResult : v variable with
                      | false =>
                          exact inductionHypothesis afterLeft (assign propagated variable false)
                            rest rightResult
                            (assign_sound propagated variable false propagatedModel valueResult)
                      | true =>
                          exact inductionHypothesis afterVariable (assign propagated variable true)
                            afterLeft leftResult
                            (assign_sound propagated variable true propagatedModel valueResult)

def accepts {State : Type} (assign : State → Nat → Bool → State)
    (close : State → Option State) (fuel : Nat) (chunks : List Nat) (state : State) : Bool :=
  (check assign close fuel (start chunks) state).isSome

theorem accepts_sound {State : Type} (assign : State → Nat → Bool → State)
    (close : State → Option State) (v : Nat → Bool) (Models : State → Prop)
    (assign_sound : ∀ s i b, Models s → v i = b → Models (assign s i b))
    (close_sound : ∀ s, Models s → ∃ t, close s = some t ∧ Models t)
    (fuel : Nat) (chunks : List Nat) (state : State)
    (accepted : accepts assign close fuel chunks state = true) : ¬ Models state := by
  intro modeled
  cases result : check assign close fuel (start chunks) state with
  | none => simp [accepts, result] at accepted
  | some rest =>
      exact check_sound assign close v Models assign_sound close_sound fuel
        (start chunks) state rest result modeled

def smokeAssign (depth : Nat) (_ : Nat) (_ : Bool) : Nat := depth + 1

def smokeClose (depth : Nat) : Option Nat := if depth = 0 then some 0 else none

theorem smoke : accepts smokeAssign smokeClose 2 [1] 0 = true := by
  decide +kernel

end W40DPLL

#print axioms W40DPLL.check_sound
#print axioms W40DPLL.accepts_sound
#print axioms W40DPLL.smoke
