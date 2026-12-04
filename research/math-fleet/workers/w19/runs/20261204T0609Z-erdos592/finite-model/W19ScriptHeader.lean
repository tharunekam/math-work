/-
Identifies the checked predicted-header handoff with the actual node code
of 591 in either incident PairTurn orientation. There is no abstract
realization assumption between the clockedHeader and Script.node terms.
-/
import W19CursorTransfer
import W19PredictedHeader

namespace W19ScriptHeader
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader

structure View (A E : Type) where
  game : Script A → LabelledGame (Option E)
  builder : ∀ t, game (.builder t) = .builder (fun n => game (t n))

def leftView {A B : Type} (q : Script B) : View A (A × B × Bool) :=
  ⟨fun p => p.interleave q, fun _ => rfl⟩

def rightView {A B : Type} (p : Script A) : View B (A × B × Bool) :=
  ⟨fun q => (cut p).interleave q, fun _ => rfl⟩

private theorem bindAssoc {A B C : Type} (p : Script A) (k : A → Script B) (h : B → Script C) :
    (p.bind k).bind h = p.bind (fun x => (k x).bind h) := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

private def openingPrefix {A : Type} (n : ℕ) (seen : List ℕ) (next : List ℕ → ℕ → Script A) :=
  (indices n).bind fun ms => .builder (fun total => next (seen.reverse ++ ms) total)

private theorem prefixSucc {A : Type} (n : ℕ) (seen : List ℕ) (next : List ℕ → ℕ → Script A) :
    openingPrefix (n+1) seen next = .builder (fun v => openingPrefix n (v::seen) next) := by
  simp only [openingPrefix,indices,Script.bind,bindAssoc,List.reverse_cons,List.append_assoc,
    List.singleton_append]

private theorem exposed {A E : Type} (v : View A E) (n : ℕ) (seen : List ℕ)
    (next : List ℕ → ℕ → Script A) (a : ℕ) :
    increasing (v.game (openingPrefix n seen next)) a =
      clockedHeader none (fun ms total => increasing (v.game (next ms total)) total) n seen a := by
  induction n generalizing seen a with
  | zero =>
    change increasing (v.game (.builder (fun t => next (seen.reverse ++ []) t))) a = _
    rw [v.builder,List.append_nil]
    rfl
  | succ n ih =>
    rw [prefixSucc,v.builder]
    change LabelledGame.builder (fun j => if a < j then
      increasing (v.game (openingPrefix n (j :: seen) next)) j else .terminal none) = _
    apply congrArg LabelledGame.builder
    funext j
    by_cases h : a < j
    · simpa [h] using ih (j::seen) j
    · simp [h]

def nodeBody {A : Type} (child : Bool → Script A) (ms : List ℕ) (total : ℕ) : Script (Word A) :=
  (children (fun i => child (decide (i ∈ ms))) total 1).bind fun xs => .done ⟨total,xs⟩

/-- Exact game-tree equality, preserving all moves, bad clocks, and terminal
labels. In particular this works under history-labelled continuations. -/
theorem actualHeader_eq {A B E : Type} (v : View B E) (child : Bool → Script A)
    (k : Word A → Script B) (n a : ℕ) :
    increasing (v.game ((node n child).bind k)) a =
      clockedHeader none (fun ms t => increasing (v.game ((nodeBody child ms t).bind k)) t) n [] a := by
  rw [← exposed v n [] (fun ms t => (nodeBody child ms t).bind k) a]
  congr 2
  simp only [node,openingPrefix,bindAssoc,Script.bind,List.reverse_nil,List.nil_append,nodeBody]
  rfl

/-- Two live actual Script nodes can make their finite predictions and then
allocate *any* appropriate common header. Use either leftView or rightView
separately for each incident pair. Only that pair's local indices are read. -/
theorem predictActualSharedNodes {A B B' E E' C D J : Type} [Finite C] [Finite D]
    (f : ℕ → ℕ) (hf : StrictMono f) (v : View B E) (w : View B' E')
    (c d : Bool → Script A) (k : Word A → Script B) (l : Word A → Script B')
    (P : Option E → Prop) (Q : Option E' → Prop) (bp : ¬ P none) (bq : ¬ Q none)
    (observe : Option E → C) (observe' : Option E' → D) (n m a b : ℕ)
    (hp : ((increasing (v.game ((node n c).bind k)) a).score P).outcome f true)
    (hq : ((increasing (w.game ((node m d).bind l)) b).score Q).outcome f true)
    (other : J → PairGame) (ho : ∀ j, (other j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ u t,
      (∀ j, (other j).outcome (f ∘ g) true) ∧
      ∀ plan : List HeaderReader, headerCount false plan = n → headerCount true plan = m →
        ∀ floor, ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ),
          xs.map Prod.fst = plan ∧ (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
          ((increasing (v.game ((nodeBody c (headerIndices false xs) total).bind k)) total).score
            (fun z => P z ∧ observe z = u)).outcome (f ∘ g) true ∧
          ((increasing (w.game ((nodeBody d (headerIndices true xs) total).bind l)) total).score
            (fun z => Q z ∧ observe' z = t)).outcome (f ∘ g) true := by
  rw [actualHeader_eq] at hp hq
  exact predictBeforeSharedHeader f hf none none _ _ P Q bp bq observe observe' n m a b hp hq other ho

end W19ScriptHeader
