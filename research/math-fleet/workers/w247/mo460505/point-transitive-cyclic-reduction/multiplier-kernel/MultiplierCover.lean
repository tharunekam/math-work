prelude
import Init.Data.Array.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Tactics

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace W247.CyclicMultiplier

inductive Query where
  | result (v : Bool)
  | ask (i : Nat) (no yes : Query)

def Query.run (bits : Nat → Bool) : Query → Bool
  | .result v => v
  | .ask i no yes => if bits i then yes.run bits else no.run bits

abbrev Assignment := List (Nat × Bool)

def lookup : Assignment → Nat → Option Bool
  | [], _ => none
  | (i, b) :: p, j => if j = i then some b else lookup p j

def Agrees (p : Assignment) (bits : Nat → Bool) : Prop :=
  ∀ i b, lookup p i = some b → bits i = b

theorem agreesPush {p : Assignment} {bits : Nat → Bool}
    (h : Agrees p bits) (i : Nat) (b : Bool) (hb : bits i = b) :
    Agrees ((i,b)::p) bits := by
  intro j y hy
  by_cases hji : j = i
  · subst j
    have hby : b = y := by simpa [lookup] using hy
    exact hb.trans hby
  · exact h j y (by simpa [lookup, hji] using hy)

def Query.force (p : Assignment) : Query → Option Bool
  | .result v => some v
  | .ask i no yes =>
    match lookup p i with
    | none => none
    | some false => no.force p
    | some true => yes.force p

theorem forceSound (p : Assignment) (bits : Nat → Bool) (hp : Agrees p bits)
    (q : Query) (v : Bool) (hv : q.force p = some v) : q.run bits = v := by
  induction q with
  | result a => simpa [Query.force, Query.run] using hv
  | ask i no yes ihNo ihYes =>
    cases h : lookup p i with
    | none => simp [Query.force,h] at hv
    | some b =>
      have hi := hp i b h
      cases b with
      | false =>
        have hn : no.force p = some v := by simpa [Query.force,h] using hv
        simpa [Query.run,hi] using ihNo hn
      | true =>
        have hy : yes.force p = some v := by simpa [Query.force,h] using hv
        simpa [Query.run,hi] using ihYes hy

structure OrbitTable where
  multiplier : Nat
  signedClass : Array Nat

-- The low bit records which signed three-orbit contains d.
-- The high bits select one of the 22 independent binary choices.
def readThird (t : OrbitTable) (d : Nat) (continueWith : Nat → Query) : Query :=
  if d = 0 then continueWith 0 else
    let c := t.signedClass[d]!
    let a := 133 - (t.multiplier*d)%133
    let b := 133 - (t.multiplier*t.multiplier*d)%133
    if c%2 = 0 then .ask (c/2) (continueWith a) (continueWith b)
    else .ask (c/2) (continueWith b) (continueWith a)

-- Starting at x, t_b after t_0 must first return on step 2, 3, or 5.
def cycleQuery (t : OrbitTable) (b x : Nat) : Nat → Nat → Query
  | 0, _ => .result false
  | fuel+1, y =>
    readThird t y (fun a =>
      readThird t ((a+133-b)%133) (fun z =>
        let next := (z+b)%133
        if next = x then .result (fuel == 3 || fuel == 2 || fuel == 0)
        else cycleQuery t b x fuel next))

inductive Cover where
  | witness (b x : Nat)
  | branch (i : Nat) (no yes : Cover)

def Cover.check (t : OrbitTable) (p : Assignment) : Cover → Bool
  | .witness b x =>
      decide ((b = 1 ∨ b = 2) ∧ x < 133 ∧
        (cycleQuery t b x 5 x).force p = some false)
  | .branch i no yes =>
      no.check t ((i,false)::p) && yes.check t ((i,true)::p)

theorem coverSound (cover : Cover) (t : OrbitTable) (bits : Nat → Bool)
    (p : Assignment) (hp : Agrees p bits) (hc : cover.check t p = true) :
    ∃ b x, (b = 1 ∨ b = 2) ∧ x < 133 ∧ (cycleQuery t b x 5 x).run bits = false := by
  induction cover generalizing p with
  | witness b x =>
    have h : (b = 1 ∨ b = 2) ∧ x < 133 ∧
        (cycleQuery t b x 5 x).force p = some false := of_decide_eq_true hc
    exact ⟨b,x,h.1,h.2.1,forceSound p bits hp _ false h.2.2⟩
  | branch i no yes ihNo ihYes =>
    have h : no.check t ((i,false)::p) = true ∧ yes.check t ((i,true)::p) = true := by
      simpa only [Cover.check,Bool.and_eq_true] using hc
    cases hi : bits i with
    | false => exact ihNo ((i,false)::p) (agreesPush hp i false hi) h.1
    | true => exact ihYes ((i,true)::p) (agreesPush hp i true hi) h.2

theorem emptyAgrees (bits : Nat → Bool) : Agrees [] bits := by
  intro i b h
  simp [lookup] at h

end W247.CyclicMultiplier
