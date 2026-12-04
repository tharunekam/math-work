/- SPDX-License-Identifier: Apache-2.0
Remembering a completed child only in a return value changes no moves,
cuts, clock or branch of either actual pair game. Thus the dormant-prefix
transfer starts with an ordinary uninstrumented winning position.
-/
import W19DormantTransfer
namespace W19RememberedPlay
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19ScriptHeader W19DormantTransfer

def sMap {A B : Type} (f : A → B) : Script A → Script B
  | .done a => .done (f a)
  | .architect t => .architect fun n => sMap f (t n)
  | .builder t => .builder fun n => sMap f (t n)
  | .cut t => .cut (sMap f t)

def gMap {A B : Type} (f : A → B) : LabelledGame A → LabelledGame B
  | .terminal a => .terminal (f a)
  | .architect t => .architect fun n => gMap f (t n)
  | .builder t => .builder fun n => gMap f (t n)

private theorem gScore {A B : Type} (p : LabelledGame A) (f : A → B) (Q : B → Prop) :
    (gMap f p).score Q = p.score (Q ∘ f) := by
  induction p with
  | terminal => rfl
  | builder t ih => exact congrArg PairGame.builder (funext ih)
  | architect t ih => exact congrArg PairGame.architect (funext ih)

private theorem smap_id {A : Type} (p : Script A) : sMap id p = p := by
  induction p with
  | done a => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

private theorem mapBind {A B C : Type} (f : B → C) (p : Script A) (k : A → Script B) :
    sMap f (p.bind k) = p.bind (fun x => sMap f (k x)) := by
  induction p with
  | done a => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done a => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

/-- Erase a remembered return and recover the original physical script exactly. -/
theorem eraseRemember {A B : Type} (p : Script A) (k : A → Script B) :
    sMap Prod.snd (remember p k) = p.bind k := by
  rw [remember,mapBind]
  apply congrArg (Script.bind p)
  funext x
  rw [mapBind]
  exact bindDone (k x)

def bothMap {A B C D : Type} (f : A → C) (g : B → D) :
    Option (A × B × Bool) → Option (C × D × Bool)
  | none => none
  | some (x,y,b) => some (f x,g y,b)

private theorem mapFinish {A B C D : Type} (p : Script A) (f : A → B)
    (k : A → C) (k' : B → D) (g : C → D) (bad : C)
    (h : ∀ x, g (k x) = k' (f x)) :
    gMap g (p.finish k bad) = (sMap f p).finish k' (g bad) := by
  induction p with
  | done a => exact congrArg LabelledGame.terminal (h a)
  | cut => rfl
  | architect t ih => exact congrArg LabelledGame.architect (funext ih)
  | builder t ih => exact congrArg LabelledGame.builder (funext ih)

theorem mapInterleave {A B C D : Type} (p : Script A) (q : Script B) (f : A → C) (g : B → D) :
    gMap (bothMap f g) (p.interleave q) = (sMap f p).interleave (sMap g q) := by
  induction p generalizing q with
  | done x => exact mapFinish q g _ _ _ _ (fun _ => rfl)
  | architect t ih => exact congrArg LabelledGame.architect (funext fun n => ih n q)
  | builder t ih => exact congrArg LabelledGame.builder (funext fun n => ih n q)
  | cut t ih =>
    induction q with
    | done y => exact mapFinish t f _ _ _ _ (fun _ => rfl)
    | cut t' iq => exact ih t'
    | architect t' iq => exact congrArg LabelledGame.architect (funext iq)
    | builder t' iq => exact congrArg LabelledGame.builder (funext iq)

private theorem mapClock {A B : Type} (p : LabelledGame (Option A)) (f : Option A → Option B)
    (h : f none = none) (n : ℕ) : gMap f (increasing p n) = increasing (gMap f p) n := by
  induction p generalizing n with
  | terminal a => rfl
  | architect t ih => exact congrArg LabelledGame.architect (funext fun k => ih k n)
  | builder t ih =>
    apply congrArg LabelledGame.builder
    funext i
    by_cases lt : n<i
    · simpa [increasing,gMap,lt] using ih i i
    · simp [gMap,lt,h]

theorem turnMap {A B C D : Type} (p : Script A) (q : Script B) (h : A → C) (j : B → D)
    (Q : Option (C × D × Bool) → Prop) (f : ℕ → ℕ) (active : Bool) (n : ℕ) :
    PairTurn f (Q ∘ bothMap h j) active p q n ↔ PairTurn f Q active (sMap h p) (sMap j q) n := by
  unfold PairTurn
  rw [← gScore, mapClock _ _ rfl, mapInterleave]
  cases active <;> rfl

/-- Plain ordinary pair payoffs already suffice: first remember the child
in the returned label without imposing any restriction, then protect its
continuing external winning residual during all future primary turns. -/
theorem protectOrdinary {B C Z E : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option E → Prop) (v : View B E) (d : ℕ) (mark : Bool)
    (k : Value d → Script B) (a : ℕ) (old : Live f P v ((sub d false).bind k) a)
    (main : Value d → Script C) (q : Script Z) (left : Bool) (floor : ℕ)
    (Q : Option (C × Z × Bool) → Prop)
    (primary : PairTurn f Q left ((sub d mark).bind main) q floor) :
    PairTurn f (fun o => Q (bothMap Prod.snd id o) ∧ guarded f P v k o)
      left (remember (sub d mark) main) q floor := by
  apply protectPrimary f hf P v d mark k a old main q left floor (Q ∘ bothMap Prod.snd id)
  apply (turnMap _ _ Prod.snd id Q f left floor).mpr
  rwa [eraseRemember,smap_id]

end W19RememberedPlay
