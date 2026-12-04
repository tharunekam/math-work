/-
Unary restrictions transfer across the two decorations of a physically
shared residual child cursor at every finite hierarchy depth. Core node
definitions and quantifier proofs are lifted from the accepted Erdős 591
proof @aliuyar1234, Apache 2.0, commit
618a8ba165fb9d0097808c5bf546444d1790f289. The finite-depth induction and
cursor statement below are new w19 work; no Ramsey or replay theorem.
-/
import W19FinishTransfer
import Mathlib.Data.Prod.Lex

namespace W19CursorTransfer
open Filter W19GamePrediction W19PlainFinish W19FinishTransfer

abbrev Tuple (X : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => X ×ₗ Tuple X n

structure Word (X : Type) where
  len : ℕ
  letters : Tuple X len


end W19CursorTransfer
namespace W19PlainFinish.Script
open W19CursorTransfer

def bind {A B : Type} (p : Script A) (k : A → Script B) : Script B :=
  match p with
  | .done x => k x
  | .architect f => .architect fun n => (f n).bind k
  | .builder f => .builder fun n => (f n).bind k
  | .cut q => .cut (q.bind k)

-- One-based indices ensure that a marked successor precedes the final one:
-- its index was drawn strictly before the move specifying the total arity.
def indices : ℕ → Script (List ℕ)
  | 0 => .done []
  | n+1 => .builder fun i => (indices n).bind fun rest => .done (i :: rest)

def children {A : Type} (child : ℕ → Script A) : (n start : ℕ) → Script (Tuple A n)
  | 0, _ => .done PUnit.unit
  | n+1, start => (child start).bind fun x =>
      (children child n (start+1)).bind fun xs => .done (toLex (x,xs))

def node {A : Type} (markedCount : ℕ) (child : Bool → Script A) : Script (Word A) :=
  (indices markedCount).bind fun marked => .builder fun total =>
    (children (fun i => child (decide (i ∈ marked))) total 1).bind fun xs =>
      .done ⟨total,xs⟩

def leaf (marked : Bool) : Script ℕ :=
  .builder fun n => if marked then .cut (.done n) else .done n


end W19PlainFinish.Script
namespace W19CursorTransfer
open Filter W19GamePrediction W19PlainFinish W19FinishTransfer W19PlainFinish.Script

private theorem forceBind {A B : Type} (f : ℕ → ℕ) (P : B → Prop) (p : Script A)
    (g : A → Script B) :
    Force f P (p.bind g) ↔ Force f (fun x => Force f P (g x)) p := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih | builder t ih => simp only [Script.bind, Force, ih]

private theorem forceConst {A : Type} (f : ℕ → ℕ) (p : Script A) (P : Prop) :
    Force f (fun _ => P) p ↔ P := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih => simp [Force, ih]
  | builder t ih => simp only [Force, ih, eventually_const]

def tupleQuantifier {A : Type} (Q : (A → Prop) → Prop) : (n : ℕ) → (Tuple A n → Prop) → Prop
  | 0, P => P PUnit.unit
  | n+1, P => Q fun x => tupleQuantifier Q n (fun xs => P (toLex (x,xs)))

def wordQuantifier {A : Type} (f : ℕ → ℕ) (Q : (A → Prop) → Prop) (P : Word A → Prop) :=
  ∀ᶠ i in atTop, tupleQuantifier Q (f i) (fun t => P ⟨f i,t⟩)

private theorem childrenForce {A : Type} (f : ℕ → ℕ) (child : ℕ → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ i P, Force f P (child i) ↔ Q P)
    (n start : ℕ) (P : Tuple A n → Prop) :
    Force f P (children child n start) ↔ tupleQuantifier Q n P := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [children, forceBind, Force, ih, hc, tupleQuantifier]

private theorem nodeForce {A : Type} (f : ℕ → ℕ) (child : Bool → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ b P, Force f P (child b) ↔ Q P)
    (d : ℕ) (P : Word A → Prop) :
    Force f P (node d child) ↔ wordQuantifier f Q P := by
  unfold node
  rw [forceBind]
  simp only [Force, forceBind, childrenForce f _ Q (fun i => hc _), forceConst,
    wordQuantifier]

def leafQuantifier (f : ℕ → ℕ) (P : ℕ → Prop) := ∀ᶠ i in atTop, P (f i)

private theorem keepBind {A B : Type} (f : ℕ → ℕ) (P : B → Prop) (p : Script A)
    (g : A → Script B) :
    Keep f P (p.bind g) ↔ Keep f (fun x => Keep f P (g x)) p := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih | builder t ih => simp only [Script.bind, Keep, ih]

private theorem keepConst {A : Type} (f : ℕ → ℕ) (p : Script A) (P : Prop) :
    Keep f (fun _ => P) p ↔ P := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih => simp [Keep, ih]
  | builder t ih => simp only [Keep, ih, eventually_const]

private theorem childrenKeep {A : Type} (f : ℕ → ℕ) (child : ℕ → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ i P, Keep f P (child i) ↔ Q P)
    (n start : ℕ) (P : Tuple A n → Prop) :
    Keep f P (children child n start) ↔ tupleQuantifier Q n P := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [children, keepBind, Keep, ih, hc, tupleQuantifier]

private theorem nodeKeep {A : Type} (f : ℕ → ℕ) (child : Bool → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ b P, Keep f P (child b) ↔ Q P)
    (d : ℕ) (P : Word A → Prop) :
    Keep f P (node d child) ↔ wordQuantifier f Q P := by
  unfold node
  rw [keepBind]
  simp only [Keep, keepBind, childrenKeep f _ Q (fun i => hc _), keepConst,
    wordQuantifier]

private theorem keepMono {A : Type} (f : ℕ → ℕ) (p : Script A) (P Q : A → Prop)
    (implies : ∀ x, P x → Q x) (h : Keep f P p) : Keep f Q p := by
  induction p with
  | done => exact implies _ h
  | cut p ih => exact ih h
  | architect t ih => exact fun i => ih i (h i)
  | builder t ih => exact h.mono fun i hi => ih _ hi

theorem bindTransfer {A B : Type} {f : ℕ → ℕ} {p q : Script A}
    {k l : A → Script B} (hp : Transfers f p q) (hkl : ∀ x, Transfers f (k x) (l x)) :
    Transfers f (p.bind k) (q.bind l) := by
  intro P h
  apply (keepBind ..).mpr
  exact keepMono f q _ _ (fun x => hkl x P) (hp _ ((forceBind ..).mp h))

theorem childrenTransfer {A : Type} {f : ℕ → ℕ} {p q : ℕ → Script A}
    (n i : ℕ) (h : ∀ j, i ≤ j → Transfers f (p j) (q j)) :
    Transfers f (children p n i) (children q n i) := by
  induction n generalizing i with
  | zero => exact fun _ h => h
  | succ n ih =>
    apply bindTransfer (h i le_rfl)
    intro x
    exact bindTransfer (ih (i+1) (fun j hj => h j (by omega))) (fun _ _ h => h)


/-- Values at height d, with leaves at height zero. -/
def Value : ℕ → Type
  | 0 => ℕ
  | d+1 => Word (Value d)

/-- The 591 marked-positive, unmarked-zero convention iterated to depth d. -/
def sub : (d : ℕ) → Bool → Script (Value d)
  | 0,b => leaf b
  | d+1,b => if b then .architect fun n => node (n+1) (sub d) else node 0 (sub d)

def quant (f : ℕ → ℕ) : (d : ℕ) → (Value d → Prop) → Prop
  | 0 => leafQuantifier f
  | d+1 => wordQuantifier f (quant f d)

theorem subForce (f : ℕ → ℕ) (d : ℕ) (b : Bool) (P : Value d → Prop) :
    Force f P (sub d b) ↔ quant f d P := by
  induction d generalizing b with
  | zero => cases b <;> rfl
  | succ d ih =>
    cases b with
    | false => exact nodeForce f (sub d) (quant f d) ih 0 P
    | true =>
      change (∃ n, Force f P (node (n+1) (sub d))) ↔ _
      constructor
      · rintro ⟨n,hn⟩
        exact (nodeForce f (sub d) (quant f d) ih (n+1) P).mp hn
      · intro h
        exact ⟨0,(nodeForce f (sub d) (quant f d) ih 1 P).mpr h⟩

theorem subKeep (f : ℕ → ℕ) (d : ℕ) (b : Bool) (P : Value d → Prop) :
    Keep f P (sub d b) ↔ quant f d P := by
  induction d generalizing b with
  | zero => cases b <;> rfl
  | succ d ih =>
    cases b with
    | false => exact nodeKeep f (sub d) (quant f d) ih 0 P
    | true =>
      change (∀ n, Keep f P (node (n+1) (sub d))) ↔ _
      constructor
      · intro h
        exact (nodeKeep f (sub d) (quant f d) ih 1 P).mp (h 0)
      · intro h n
        exact (nodeKeep f (sub d) (quant f d) ih (n+1) P).mpr h

theorem subTransfer (f : ℕ → ℕ) (d : ℕ) (b t : Bool) : Transfers f (sub d b) (sub d t) :=
  fun P h => (subKeep f d t P).mpr ((subForce f d b P).mp h)

/-- Exactly the childRun of the actual shared cursor, with an arbitrary
per-view fixed mark list and the same physical tuple constructor. -/
def cursorRun {V B : Type} (d n start : ℕ) (put : Tuple (Value d) n → V)
    (marks : List ℕ) (k : V → Script B) : Script B :=
  (children (fun i => sub d (decide (i ∈ marks))) n start).bind fun xs => k (put xs)

/-- Supports different mark lists and continuation decorations. Iterating this
lemma through a finite stack of open nodes yields the actual unary transfer;
it does not rely on geometric LCA-profile consistency or an online simulation. -/
theorem sharedCursorTransfer {V B : Type} (f : ℕ → ℕ) (d n start : ℕ)
    (put : Tuple (Value d) n → V) (ms ts : List ℕ) (k l : V → Script B)
    (next : ∀ v, Transfers f (k v) (l v)) :
    Transfers f (cursorRun d n start put ms k) (cursorRun d n start put ts l) := by
  exact bindTransfer (childrenTransfer n start (fun _ _ => subTransfer f d _ _)) (fun xs => next (put xs))

end W19CursorTransfer
