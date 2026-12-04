/- SPDX-License-Identifier: Apache-2.0
Decode an already allocated finite physical leaf row into a common tape.
The interpretation theorem is equality with the ordinary 591 cursorRun
on each side, not a new transition or assumed correspondence relation.
-/
import W19MarkedTape
namespace W19RealRowTape
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19MarkedTape

def role (a b : Bool) : Option HeaderReader :=
  match a,b with
  | false,false => none
  | true,false => some .first
  | false,true => some .second
  | true,true => some .both

def bits (r : Option HeaderReader) (b : Bool) : Bool :=
  match r with | none => false | some t => t.reads b

theorem bits_role (a b side : Bool) :
    bits (role a b) side = if side then b else a := by cases a <;> cases b <;> cases side <;> rfl

def rangeTags (r : ℕ → Option HeaderReader) : ℕ → ℕ → List HeaderReader → List HeaderReader
  | 0,_,tail => tail
  | n+1,s,tail => (r s).toList ++ rangeTags r n (s+1) tail

def deposit {A : Type} {w} (o : Option HeaderReader) (f : ℕ → Tape A w) :
    Tape A (o.toList++w) :=
  match o with
  | none => .plain f
  | some a => .mark a f

def tape {A : Type} {tail : List HeaderReader} (r : ℕ → Option HeaderReader) :
    (n s : ℕ) → (Tuple ℕ n → Tape A tail) → Tape A (rangeTags r n s tail)
  | 0,_,k => k PUnit.unit
  | n+1,s,k => deposit (r s) (fun x => tape r n (s+1) (fun ys => k (toLex (x,ys))))

private theorem assoc {A B C : Type} (p : Script A) (k : A → Script B) (j : B → Script C) :
    (p.bind k).bind j = p.bind fun a => (k a).bind j := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg Script.cut ih
  | builder _ ih => exact congrArg Script.builder (funext ih)
  | architect _ ih => exact congrArg Script.architect (funext ih)

theorem deposit_view {A : Type} {w} (o : Option HeaderReader) (f : ℕ → Tape A w) (b : Bool) :
    view (deposit o f) b=(leaf (bits o b)).bind fun x => view (f x) b := by
  rcases o with _|r
  · rfl
  · cases r <;> cases b <;> rfl

theorem tape_view {A : Type} {tail : List HeaderReader} (r : ℕ → Option HeaderReader)
    (n s : ℕ) (k : Tuple ℕ n → Tape A tail) (b : Bool) :
    view (tape r n s k) b =
      (children (fun i => leaf (bits (r i) b)) n s).bind (fun ys => view (k ys) b) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change view (deposit (r s) _) b=_
    rw [deposit_view]
    simp only [children,assoc,Script.bind]
    apply congrArg (Script.bind (leaf (bits (r s) b)))
    funext x
    exact ih (s+1) (fun ys => k (toLex (x,ys)))

def plainTape {A : Type} : (p : Script A) → Plain p → Tape A []
  | .done x,_ => .done x
  | .builder n,h => .plain (fun x => plainTape (n x) (h x))
  | .architect _,h => False.elim h
  | .cut _,h => False.elim h

theorem plain_view {A : Type} (p : Script A) (hp : Plain p) (b : Bool) :
    view (plainTape p hp) b=p := by
  induction p with
  | done => rfl
  | builder n ih => exact congrArg Script.builder (funext fun x => ih x (hp x))
  | architect | cut => exact hp.elim

def marks (ms ts : List ℕ) (i : ℕ) := role (decide (i∈ms)) (decide (i∈ts))

/-- Actual last-block child cursor on both sides, including every real
unmarked physical leaf, its placement in the shared return value, and an
arbitrary possibly branching plain continuation after the row. -/
theorem actual {A V : Type} (ms ts : List ℕ) (n s : ℕ) (put : Tuple ℕ n → V)
    (k : V → Script A) (hk : ∀ v, Plain (k v)) :
    ∃ t : Tape A (rangeTags (marks ms ts) n s []),
      view t false=cursorRun 0 n s put ms k ∧ view t true=cursorRun 0 n s put ts k := by
  let t := tape (marks ms ts) n s (fun ys => plainTape (k (put ys)) (hk _))
  refine ⟨t,?_,?_⟩ <;> simp [t,tape_view,marks,bits_role,plain_view,cursorRun,sub] <;> rfl

end W19RealRowTape
