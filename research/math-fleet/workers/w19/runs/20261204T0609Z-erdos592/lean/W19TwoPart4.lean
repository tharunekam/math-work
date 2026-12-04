/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart3


namespace Erdos591Proof.HeightTwoGame
open Set

-- A schedule says which simultaneous games read each number. This permits
-- common maxima and overlapping sets of marked indices, with different
-- history-dependent thresholds for every game.
def projection {I : Type} [DecidableEq I] (i : I) :
    List (Finset I × ℕ) → List ℕ
  | [] => []
  | (js,k) :: rest =>
    if i ∈ js then k :: projection i rest else projection i rest

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Set Ordinal

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- Membership in a large one-tree set can be maintained against every
-- Architect choice while interleaving the construction with another tree.
def Keep {A : Type} (f : ℕ → ℕ) (P : A → Prop) : Script A → Prop
  | .done x => P x
  | .architect t => ∀ n, Keep f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keep f P (t (f k))
  | .cut p => Keep f P p

theorem keepBind {A B : Type} (f : ℕ → ℕ) (P : B → Prop) (p : Script A)
    (g : A → Script B) :
    Keep f P (p.bind g) ↔ Keep f (fun x => Keep f P (g x)) p := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih | builder t ih => simp only [Script.bind, Keep, ih]

theorem keepConst {A : Type} (f : ℕ → ℕ) (p : Script A) (P : Prop) :
    Keep f (fun _ => P) p ↔ P := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih => simp [Keep, ih]
  | builder t ih => simp only [Keep, ih, eventually_const]

theorem childrenKeep {A : Type} (f : ℕ → ℕ) (child : ℕ → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ i P, Keep f P (child i) ↔ Q P)
    (n start : ℕ) (P : Tuple A n → Prop) :
    Keep f P (children child n start) ↔ tupleQuantifier Q n P := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [children, keepBind, Keep, ih, hc, tupleQuantifier]

theorem nodeKeep {A : Type} (f : ℕ → ℕ) (child : Bool → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ b P, Keep f P (child b) ↔ Q P)
    (d : ℕ) (P : Word A → Prop) :
    Keep f P (node d child) ↔ wordQuantifier f Q P := by
  unfold node
  rw [keepBind]
  simp only [Keep, keepBind, childrenKeep f _ Q (fun i => hc _), keepConst,
    wordQuantifier]

theorem treeKeep (f : ℕ → ℕ) (P : Tree → Prop) : Keep f P tree ↔ Force f P tree := by
  have hLeaf (b : Bool) (Q : ℕ → Prop) : Keep f Q (leaf b) ↔ leafQuantifier f Q := by
    cases b <;> rfl
  have hBlock (b : Bool) (Q : Word ℕ → Prop) :
      Keep f Q (block b) ↔ wordQuantifier f (leafQuantifier f) Q := by
    cases b <;> simp [block, Keep, nodeKeep f leaf _ hLeaf]
  rw [treeForce]
  simp [tree, Keep, nodeKeep f block _ hBlock]

def Keeps {A : Type} (f : ℕ → ℕ) (P : A → Prop) : LabelledGame A → Prop
  | .terminal x => P x
  | .architect t => ∀ n, Keeps f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keeps f P (t (f k))

theorem keepsFinish {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (k : A → B) (bad : B) (hb : Q bad) (h : Keep f P p)
    (hk : ∀ x, P x → Q (k x)) : Keeps f Q (p.finish k bad) := by
  induction p with
  | done x => exact hk x h
  | cut => exact hb
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

theorem keepsUntil {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (q : Script A) (stop : A → LabelledGame B) (resume : Script A → LabelledGame B)
    (hs : ∀ x, P x → Keeps f Q (stop x))
    (hr : ∀ t, Keep f P t → Keeps f Q (resume t)) (h : Keep f P q) :
    Keeps f Q (q.untilCut stop resume) := by
  induction q with
  | done x => exact hs x h
  | cut t => exact hr t h
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

def pairProperty {A B : Type} (P : A → Prop) (Q : B → Prop) :
    Option (A × B × Bool) → Prop
  | none => True
  | some (x,y,_) => P x ∧ Q y

theorem keepsInterleave {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (q : Script B) (hp : Keep f P p) (hq : Keep f Q q) :
    Keeps f (pairProperty P Q) (p.interleave q) := by
  induction p generalizing q with
  | done x => exact keepsFinish _ _ _ _ _ _ trivial hq fun _ hy => ⟨hp,hy⟩
  | architect t ih => exact fun n => ih n q (hp n) hq
  | builder t ih => exact hp.mono fun n hn => ih _ q hn hq
  | cut t ih =>
    apply keepsUntil f Q _ q _ _ _ _ hq
    · intro y hy
      exact keepsFinish _ _ _ _ _ _ trivial hp fun _ hx => ⟨hx,hy⟩
    · exact fun r hr => ih r hp hr

theorem keepsIncreasing {A : Type} (f : ℕ → ℕ) (P : Option A → Prop)
    (hb : P none) (t : LabelledGame (Option A)) (last : ℕ) (h : Keeps f P t) :
    Keeps f P (increasing t last) := by
  induction t generalizing last with
  | terminal => exact h
  | architect t ih => exact fun n => ih n last (h n)
  | builder t ih =>
    apply h.mono
    intro i hi
    change Keeps f P (if last < f i then _ else _)
    split
    · exact ih _ _ hi
    · exact hb

theorem winningWitness {A : Type} (t : LabelledGame A) (f : ℕ → ℕ) (P Q : A → Prop)
    (h : (t.score P).outcome f true) (hq : Keeps f Q t) : ∃ a, P a ∧ Q a := by
  induction t with
  | terminal a => exact ⟨a,h,hq⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih _ hi (hq i)
  | builder t ih =>
    obtain ⟨i,hi,qi⟩ := (h.and hq).exists
    exact ih _ hi qi

-- Every winning strategy gives a blue edge even if separate large
-- restrictions are imposed on its two endpoints.
theorem winningEdgeWithin (G : SimpleGraph Tree) (f : ℕ → ℕ) (inside : Bool)
    (win : (game.score (wins G inside)).outcome f true) (P Q : Tree → Prop)
    (hp : Force f P tree) (hq : Force f Q tree) :
    ∃ x y, P x ∧ Q y ∧ G.Adj x y := by
  have keep := keepsInterleave f P Q tree tree ((treeKeep _ _).mpr hp) ((treeKeep _ _).mpr hq)
  obtain ⟨r,hr,hs⟩ := winningWitness game f _ _ win
    (keepsIncreasing f _ trivial _ 0 keep)
  obtain _ | ⟨x,y,b⟩ := r
  · exact hr.elim
  · exact ⟨x,y,hs.1,hs.2,hr.1⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- After its last marked leaf, a tree has only ordinary Builder labels left.
def Plain {A : Type} : Script A → Prop
  | .done _ => True
  | .builder t => ∀ n, Plain (t n)
  | .architect _ | .cut _ => False

theorem plainNoCuts {A : Type} (p : Script A) (h : Plain p) : NoCuts p := by
  induction p with
  | done => trivial
  | cut | architect => exact h.elim
  | builder t ih => exact fun n => ih n (h n)

theorem plainCompatible {A : Type} (p : Script A) (h : Plain p) (f : ℕ → ℕ) :
    Compatible (fun P => Force f P p) := by
  intro P R hp hr
  induction p with
  | done x => exact ⟨x,hp,hr⟩
  | cut | architect => exact h.elim
  | builder t ih =>
    obtain ⟨i,hi,ki⟩ := (hp.and hr).exists
    exact ih _ (h _) hi ki

-- In an inside game the second tree must finish first. If it asks to switch
-- while the first tree has no cuts left, all completions are outside.
theorem insideReturn (G : SimpleGraph Tree) (p q : Script Tree) (hp : NoCuts p)
    (f : ℕ → ℕ) (last : ℕ)
    (h : ((increasing ((Script.cut p).interleave q) last).score (wins G true)).outcome f true) :
    Force f (fun y => Force f (fun x => G.Adj x y) p) q := by
  induction q generalizing last with
  | done y =>
    have ht := finishForce p _ (wins G true) (fun hn => hn) f last h
    have mono (s : Script Tree) (hs : Force f (fun x => wins G true (some (x,y,true))) s) :
        Force f (fun x => G.Adj x y) s := by
      induction s with
      | done => exact hs.1
      | cut s ih => exact ih hs
      | architect t ih =>
        obtain ⟨i,hi⟩ := hs
        exact ⟨i,ih i hi⟩
      | builder t ih => exact hs.mono fun i hi => ih _ hi
    exact mono p ht
  | cut q =>
    have bad := noCutsFirst p q hp (wins G true) (fun hn => hn) f last h
    obtain ⟨x,hx⟩ := forceWitness _ _ _ bad
    obtain ⟨y,hy⟩ := forceWitness _ _ _ hx
    exact Bool.noConfusion hy.2
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih _ _ hi⟩
  | builder t ih =>
    change ∀ᶠ i in atTop, ((if last < f i then increasing ((Script.cut p).interleave (t (f i))) (f i)
      else LabelledGame.terminal none).score (wins G true)).outcome f true at h
    filter_upwards [h] with i hi
    split at hi
    · exact ih _ _ hi
    · exact False.elim hi

-- This covers the inside configuration where the first cut of the first
-- tree leaves only an unmarked suffix, before the second tree has started.
theorem insideSingleCutTriangle (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (win : (game.score (wins G true)).outcome f true) (p : Script Tree)
    (hp : Plain p) (last : ℕ)
    (h : ((increasing ((Script.cut p).interleave tree) last).score (wins G true)).outcome f true) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  let good (y : Tree) := Force f (fun x => G.Adj x y) p
  have hg := insideReturn G p tree (plainNoCuts p hp) f last h
  obtain ⟨y,z,hy,hz,hyz⟩ := winningEdgeWithin G f true win good good hg hg
  obtain ⟨x,hxy,hxz⟩ := plainCompatible p hp f _ _ hy hz
  exact ⟨x,y,z,hxy,hxz,hyz⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- A concrete one-tree play records both branching decisions and the exact
-- Builder integers. This distinguishes two decorations of the same tree.
inductive Event
  | architect (n : ℕ)
  | builder (n : ℕ)
  | cut
deriving DecidableEq

inductive Reads {A : Type} : Script A → List Event → A → Prop
  | done (x : A) : Reads (.done x) [] x
  | architect {t : ℕ → Script A} {n s x} :
      Reads (t n) s x → Reads (.architect t) (.architect n :: s) x
  | builder {t : ℕ → Script A} {n s x} :
      Reads (t n) s x → Reads (.builder t) (.builder n :: s) x
  | cut {t : Script A} {s x} : Reads t s x → Reads (.cut t) (.cut :: s) x

theorem readsBind {A B : Type} {p : Script A} {k : A → Script B} {s t x y}
    (hs : Reads p s x) (ht : Reads (k x) t y) : Reads (p.bind k) (s ++ t) y := by
  induction hs with
  | done => exact ht
  | architect _ ih => exact .architect (ih ht)
  | builder _ ih => exact .builder (ih ht)
  | cut _ ih => exact .cut (ih ht)

theorem readsIndices (m : List ℕ) : Reads (Script.indices m.length)
    (m.map Event.builder) m := by
  induction m with
  | nil => exact .done []
  | cons i m ih =>
    apply Reads.builder
    simpa using readsBind (k := fun rest => Script.done (i :: rest)) ih (.done _)

def makeTuple {A B : Type} (g : A → B) : (xs : List A) → Tuple B xs.length
  | [] => PUnit.unit
  | x :: xs => toLex (g x, makeTuple g xs)

def indexedMoves {A : Type} (g : ℕ → A → List Event) :
    ℕ → List A → List Event
  | _, [] => []
  | i, x :: xs => g i x ++ indexedMoves g (i+1) xs

def IndexedAll {A : Type} (P : ℕ → A → Prop) : ℕ → List A → Prop
  | _, [] => True
  | i, x :: xs => P i x ∧ IndexedAll P (i+1) xs

theorem readsChildren {A B : Type} (child : ℕ → Script B) (g : A → B)
    (ev : ℕ → A → List Event) (xs : List A) (start : ℕ)
    (h : IndexedAll (fun i x => Reads (child i) (ev i x) (g x)) start xs) :
    Reads (Script.children child xs.length start) (indexedMoves ev start xs) (makeTuple g xs) := by
  induction xs generalizing start with
  | nil => exact .done _
  | cons x xs ih =>
    apply readsBind h.1
    have hr := readsBind (B := Tuple B (xs.length+1))
      (k := fun ys : Tuple B xs.length => Script.done (toLex (g x,ys)))
      (ih _ h.2) (.done _)
    rw [List.append_nil] at hr
    exact hr

structure MarkedBlock where
  leaves : List ℕ
  marked : List ℕ

def MarkedBlock.word (b : MarkedBlock) : Word ℕ := ⟨b.leaves.length, makeTuple id b.leaves⟩

def leafMoves (marked : List ℕ) (i x : ℕ) : List Event :=
  .builder x :: (if i ∈ marked then [.cut] else [])

theorem readsLeaf (marked : List ℕ) (i x : ℕ) :
    Reads (Script.leaf (decide (i ∈ marked))) (leafMoves marked i x) x := by
  by_cases hi : i ∈ marked
  · simpa [Script.leaf,leafMoves,hi] using
      (Reads.builder (Reads.cut (Reads.done x)) :
        Reads (.builder fun n => .cut (.done n)) [.builder x,.cut] x)
  · simpa [Script.leaf,leafMoves,hi] using
      (Reads.builder (Reads.done x) : Reads (.builder Script.done) [.builder x] x)

def nodeMoves (m : List ℕ) (size : ℕ) (body : List Event) :=
  m.map Event.builder ++ .builder size :: body

theorem readsNode {A B : Type} (child : Bool → Script B) (m : List ℕ)
    (g : A → B) (ev : ℕ → A → List Event) (xs : List A)
    (h : IndexedAll (fun i x => Reads (child (decide (i ∈ m))) (ev i x) (g x)) 1 xs) :
    Reads (Script.node m.length child) (nodeMoves m xs.length (indexedMoves ev 1 xs))
      ⟨xs.length,makeTuple g xs⟩ := by
  apply readsBind (readsIndices m)
  apply Reads.builder
  simpa using readsBind (k := fun t => Script.done (Word.mk xs.length t))
    (readsChildren _ g ev xs 1 h) (.done _)

theorem indexedAllOfForall {A : Type} {P : ℕ → A → Prop} (h : ∀ i x, P i x)
    (xs : List A) (start : ℕ) : IndexedAll P start xs := by
  induction xs generalizing start with
  | nil => trivial
  | cons x xs ih => exact ⟨h _ _,ih _⟩

def MarkedBlock.moves (b : MarkedBlock) : List Event :=
  let body := nodeMoves b.marked b.leaves.length (indexedMoves (leafMoves b.marked) 1 b.leaves)
  if b.marked = [] then body else .architect (b.marked.length - 1) :: body

theorem MarkedBlock.reads (b : MarkedBlock) :
    Reads (Script.block (decide (b.marked ≠ []))) b.moves b.word := by
  have hb := readsNode Script.leaf b.marked id (leafMoves b.marked) b.leaves
    (indexedAllOfForall (readsLeaf b.marked) _ _)
  cases h : b.marked with
  | nil => simpa [Script.block, MarkedBlock.moves, MarkedBlock.word, h] using hb
  | cons i m =>
    simp only [h, List.cons_ne_nil, ne_eq, not_false_eq_true, decide_true, Script.block,
      if_true, MarkedBlock.moves, if_false, List.length_cons, Nat.add_one_sub_one]
    apply Reads.architect
    simpa [h,MarkedBlock.word] using hb

structure MarkedTree where
  blocks : List MarkedBlock
  marked : List ℕ

def MarkedTree.word (t : MarkedTree) : Tree := ⟨t.blocks.length,makeTuple MarkedBlock.word t.blocks⟩

def MarkedTree.moves (t : MarkedTree) : List Event :=
  .architect t.marked.length :: nodeMoves t.marked t.blocks.length
    (indexedMoves (fun _ b => b.moves) 1 t.blocks)

-- The projection of marked leaves to their block indices determines exactly
-- which blocks receive a branching move from the Architect.
def MarkedTree.consistent (t : MarkedTree) :=
  IndexedAll (fun i (b : MarkedBlock) => i ∈ t.marked ↔ b.marked ≠ []) 1 t.blocks

theorem MarkedTree.reads (t : MarkedTree) (h : t.consistent) :
    Reads Script.tree t.moves t.word := by
  apply Reads.architect
  apply readsNode
  have aux (xs : List MarkedBlock) (start : ℕ)
      (ht : IndexedAll (fun i (b : MarkedBlock) => i ∈ t.marked ↔ b.marked ≠ []) start xs) :
      IndexedAll (fun i (b : MarkedBlock) =>
        Reads (Script.block (decide (i ∈ t.marked))) b.moves b.word) start xs := by
    induction xs generalizing start with
    | nil => trivial
    | cons b xs ih =>
      refine ⟨?_,ih _ ht.2⟩
      simpa only [propext ht.1] using b.reads
  exact aux _ _ h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

def Event.number : Event → Option ℕ
  | .builder n => some n
  | _ => none

theorem numbersNode (m : List ℕ) (n : ℕ) (s : List Event) :
    (nodeMoves m n s).filterMap Event.number = m ++ n :: s.filterMap Event.number := by
  simp [nodeMoves, List.filterMap_map, Function.comp_def, Event.number]

theorem numbersLeaves (m : List ℕ) (xs : List ℕ) (i : ℕ) :
    (indexedMoves (leafMoves m) i xs).filterMap Event.number = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases hi : i ∈ m <;> simp [indexedMoves,leafMoves,hi,List.filterMap_cons,Event.number,ih]

def MarkedBlock.numbers (b : MarkedBlock) : List ℕ := b.marked ++ b.leaves.length :: b.leaves

theorem MarkedBlock.builderMoves (b : MarkedBlock) :
    b.moves.filterMap Event.number = b.numbers := by
  by_cases h : b.marked = [] <;>
    simp [MarkedBlock.moves, h, List.filterMap_cons, Event.number, MarkedBlock.numbers, numbersNode,numbersLeaves]

theorem numbersBlocks (xs : List MarkedBlock) (i : ℕ) :
    (indexedMoves (fun _ b => b.moves) i xs).filterMap Event.number =
      xs.flatMap MarkedBlock.numbers := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [indexedMoves,MarkedBlock.builderMoves,ih]

def MarkedTree.numbers (t : MarkedTree) :=
  t.marked ++ t.blocks.length :: t.blocks.flatMap MarkedBlock.numbers

theorem MarkedTree.builderMoves (t : MarkedTree) :
    t.moves.filterMap Event.number = t.numbers := by
  simp [MarkedTree.moves,List.filterMap_cons,Event.number,MarkedTree.numbers,numbersNode,numbersBlocks]

def activeBlocks : ℕ → List MarkedBlock → List ℕ
  | _, [] => []
  | i, b :: bs =>
    if b.marked = [] then activeBlocks (i+1) bs else i :: activeBlocks (i+1) bs

theorem activeLower (i : ℕ) (bs : List MarkedBlock) :
    ∀ j ∈ activeBlocks i bs, i ≤ j := by
  induction bs generalizing i with
  | nil => simp [activeBlocks]
  | cons b bs ih =>
    intro j hj
    rw [activeBlocks] at hj
    split at hj
    · exact (Nat.le_succ _).trans (ih _ _ hj)
    · rcases List.mem_cons.mp hj with rfl | hj
      · rfl
      · exact (Nat.le_succ _).trans (ih _ _ hj)

theorem indexedChange {A : Type} {P Q : ℕ → A → Prop} (xs : List A) (i : ℕ)
    (h : IndexedAll P i xs) (f : ∀ j ≥ i, ∀ x, P j x → Q j x) : IndexedAll Q i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨f i le_rfl x h.1, ih _ h.2 fun j hij => f j ((Nat.le_succ i).trans hij)⟩

theorem consistentActive (i : ℕ) (bs : List MarkedBlock) :
    IndexedAll (fun j (b : MarkedBlock) => j ∈ activeBlocks i bs ↔ b.marked ≠ []) i bs := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    have hn : i ∉ activeBlocks (i+1) bs := fun h => (Nat.not_succ_le_self i) (activeLower _ _ _ h)
    by_cases he : b.marked = []
    · simp only [activeBlocks, if_pos he, IndexedAll]
      exact ⟨by simp [hn,he],ih _⟩
    · simp only [activeBlocks, if_neg he, IndexedAll]
      refine ⟨by simp [he],indexedChange _ _ (ih _) ?_⟩
      intro j hj x hx
      simpa [Nat.ne_of_gt hj] using hx

def decorate (bs : List MarkedBlock) : MarkedTree := ⟨bs,activeBlocks 1 bs⟩

def pruneBlocks (keep : ℕ → ℕ → Bool) : ℕ → List MarkedBlock → List MarkedBlock
  | _, [] => []
  | i, b :: bs => {b with marked := b.marked.filter (keep i)} :: pruneBlocks keep (i+1) bs

theorem pruneActive (keep : ℕ → ℕ → Bool) (i : ℕ) (bs : List MarkedBlock) :
    (activeBlocks i (pruneBlocks keep i bs)).Sublist (activeBlocks i bs) := by
  induction bs generalizing i with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [pruneBlocks, activeBlocks]
    by_cases he : b.marked = []
    · simpa [he] using ih (i+1)
    · rw [if_neg he]
      split
      · exact (ih _).cons _
      · exact (ih _).cons_cons _

theorem pruneLength (keep : ℕ → ℕ → Bool) (i : ℕ) (bs : List MarkedBlock) :
    (pruneBlocks keep i bs).length = bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [pruneBlocks, ih]

theorem pruneWord (keep : ℕ → ℕ → Bool) (i : ℕ) (bs : List MarkedBlock) :
    (decorate (pruneBlocks keep i bs)).word = (decorate bs).word := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    let add (w : Tree) : Tree := ⟨w.len+1,toLex (b.word,w.letters)⟩
    exact congrArg add (ih (i+1))

-- Dropping any collection of marked leaves deletes Builder moves and keeps
-- the completed tree. Each surviving marked block still has a legal positive
-- branching move, even when pruning has removed every mark in other blocks.
end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- The Boolean at the left of Weave is the currently active tree (true for
-- the first). Its final Boolean gives the inside/outside classification.
inductive Weave : Bool → List Event → List Event → List Event → Bool → Prop
  | finishLeft {s} : Event.cut ∉ s → Weave true [] s s false
  | finishRight {s} : Event.cut ∉ s → Weave false s [] s true
  | leftMove {e s t u b} : e ≠ .cut → Weave true s t u b →
      Weave true (e :: s) t (e :: u) b
  | rightMove {e s t u b} : e ≠ .cut → Weave false s t u b →
      Weave false s (e :: t) (e :: u) b
  | leftCut {s t u b} : Weave false s t u b → Weave true (.cut :: s) t u b
  | rightCut {s t u b} : Weave true s t u b → Weave false s (.cut :: t) u b

inductive Follows {A : Type} : LabelledGame A → List Event → A → Prop
  | done (a : A) : Follows (.terminal a) [] a
  | architect {t : ℕ → LabelledGame A} {n s a} :
      Follows (t n) s a → Follows (.architect t) (.architect n :: s) a
  | builder {t : ℕ → LabelledGame A} {n s a} :
      Follows (t n) s a → Follows (.builder t) (.builder n :: s) a

theorem followsFinish {A B : Type} {p : Script A} {s x} (h : Reads p s x)
    (k : A → B) (bad : B) (hn : Event.cut ∉ s) : Follows (p.finish k bad) s (k x) := by
  induction h with
  | done => exact .done _
  | architect h ih => exact .architect (ih (fun hm => hn (List.mem_cons_of_mem _ hm)))
  | builder h ih => exact .builder (ih (fun hm => hn (List.mem_cons_of_mem _ hm)))
  | cut => exact (hn List.mem_cons_self).elim

def turn {A B : Type} (first : Bool) (p : Script A) (q : Script B) :=
  if first then p.interleave q else
    q.untilCut (fun y => p.finish (fun x => some (x,y,true)) none)
      (fun next => p.interleave next)

theorem followsWeave {A B : Type} {first b : Bool} {s t u : List Event}
    (hw : Weave first s t u b) {p : Script A} {q : Script B} {x y}
    (hp : Reads p s x) (hq : Reads q t y) :
    Follows (turn first p q) u (some (x,y,b)) := by
  induction hw generalizing p q with
  | finishLeft hn => cases hp; exact followsFinish hq _ _ hn
  | finishRight hn => cases hq; exact followsFinish hp _ _ hn
  | leftMove he _ ih =>
    cases hp with
    | architect ht => exact .architect (ih ht hq)
    | builder ht => exact .builder (ih ht hq)
    | cut => exact (he rfl).elim
  | rightMove he _ ih =>
    cases hq with
    | architect ht => exact .architect (ih hp ht)
    | builder ht => exact .builder (ih hp ht)
    | cut => exact (he rfl).elim
  | leftCut _ ih => cases hp with | cut ht => exact ih ht hq
  | rightCut _ ih => cases hq with | cut ht => exact ih hp ht

theorem followsIncreasing {A : Type} {p : LabelledGame (Option A)} {s a}
    (h : Follows p s a) (last : ℕ) (hs : (last :: s.filterMap Event.number).Pairwise (· < ·)) :
    Follows (increasing p last) s a := by
  induction h generalizing last with
  | done => exact .done _
  | architect ht ih => exact .architect (ih last hs)
  | @builder t n s a ht ih =>
    have hp : (last :: n :: s.filterMap Event.number).Pairwise (· < ·) := hs
    have hl := (List.pairwise_cons.mp hp).1 n List.mem_cons_self
    apply Follows.builder
    simpa [hl] using ih n (List.pairwise_cons.mp hp).2

-- These conditions suffice for a pair of decorated trees to be an actual
-- legal play, with exactly the specified sequence of Architect and Builder moves.
theorem followsGame (t u : MarkedTree) (ht : t.consistent) (hu : u.consistent)
    (s : List Event) (b : Bool) (hw : Weave true t.moves u.moves s b)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    Follows game s (some (t.word,u.word,b)) :=
  followsIncreasing (followsWeave hw (t.reads ht) (u.reads hu)) 0 hs

end Erdos591Proof.HeightTwoGame
