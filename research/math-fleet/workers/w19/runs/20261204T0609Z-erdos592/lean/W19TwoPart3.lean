/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart2


namespace Erdos591Proof
open Set

def tupleMap {X Y : Type} (f : X → Y) : (n : ℕ) → Tuple X n → Tuple Y n
  | 0, _ => PUnit.unit
  | n+1, x => toLex (f (ofLex x).1, tupleMap f n (ofLex x).2)

def Word.map {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  ⟨w.len, tupleMap f w.len w.letters⟩

structure PairPattern where
  arity : ℕ
  left : Word (Word (Fin arity))
  right : Word (Word (Fin arity))

instance : Countable PairPattern :=
  Function.Injective.countable
    (f := fun p : PairPattern => (⟨p.arity,(p.left,p.right)⟩ :
      Σ k, Word (Word (Fin k)) × Word (Word (Fin k))))
    (by rintro ⟨k,x,y⟩ ⟨j,u,v⟩ h; cases h; rfl)

def PairPattern.edge (p : PairPattern) (G : SimpleGraph (Word (Word ℕ)))
    (labels : List ℕ) (hlen : labels.length = p.arity) : Prop :=
  let f (i : Fin p.arity) := labels[i.val]'(hlen.symm ▸ i.isLt)
  G.Adj (p.left.map (Word.map f)) (p.right.map (Word.map f))

-- Simultaneously stabilize every way of interleaving two words with a fixed
-- shape. The threshold can depend on both shapes and on the interleaving.
end Erdos591Proof

namespace Erdos591Proof
open Set

-- A finite diagram of colored edges using the same k labels is realized by
-- one assignment of those labels. The cutoff is the largest of the finitely
-- many individual cutoffs.
end Erdos591Proof

namespace Erdos591Proof
open Ordinal

-- If a full independent copy is absent, arbitrarily high neighborhood ranks
-- occur on full copies themselves. This applies again inside each full copy.
end Erdos591Proof

namespace Erdos591Proof

open Ordinal Set

-- A completion has b unopened blocks left after the l outstanding leaves of
-- its current block. Opening a new block can give arbitrarily many leaves.
-- Choosing a leaf gives infinitely many ordered, disjoint sets of completions.
def FreeCompletions {X : Type} [LinearOrder X] : ℕ → ℕ → Set X → Prop
  | 0, 0, s => s.Nonempty
  | b+1, 0, s => ∀ k, ∃ m ≥ k, ∃ t ⊆ s, FreeCompletions b m t
  | b, l+1, s => ∃ t : ℕ → Set X, (∀ i, t i ⊆ s) ∧
      (∀ i j, i < j → ∀ x ∈ t i, ∀ y ∈ t j, x < y) ∧
      ∀ i, FreeCompletions b l (t i)
termination_by b l _ => (b,l)

theorem orderedBranches {X : Type} [LinearOrder X] [WellFoundedLT X]
    {s : Set X} {t : ℕ → Set X} {a : Ordinal.{0}}
    (sub : ∀ i, t i ⊆ s) (sep : ∀ i j, i < j → ∀ x ∈ t i, ∀ y ∈ t j, x < y)
    (large : ∀ i, a ≤ typeLT (t i)) : a * ω ≤ typeLT s := by
  have emb (i : ℕ) := fit ((type_toType a).le.trans (large i))
  choose f hf using emb
  let g (z : ℕ ×ₗ a.ToType) : s :=
    ⟨(f (ofLex z).1 (ofLex z).2).val, sub _ (f _ _).property⟩
  have hg : StrictMono g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases Prod.Lex.lt_iff.mp h with hij | ⟨rfl,hxy⟩
    · exact sep _ _ hij _ (f i x).property _ (f j y).property
    · exact hf i hxy
  simpa only [lexProductType, type_nat_lt, type_toType] using monoBound hg

theorem leafBound {X : Type} [LinearOrder X] [WellFoundedLT X] (b : ℕ)
    (a : Ordinal.{0}) (base : ∀ s : Set X, FreeCompletions b 0 s → a ≤ typeLT s)
    (l : ℕ) (s : Set X) (h : FreeCompletions b l s) : a * ω ^ l ≤ typeLT s := by
  induction l generalizing s with
  | zero => simpa using base s h
  | succ l ih =>
    rw [FreeCompletions] at h
    obtain ⟨t,sub,sep,ht⟩ := h
    rw [pow_succ, ← mul_assoc]
    exact orderedBranches sub sep (fun i => ih _ (ht i))

theorem freeCompletionsBound {X : Type} [LinearOrder X] [WellFoundedLT X] (b l : ℕ)
    (s : Set X) (h : FreeCompletions b l s) :
    ((ω : Ordinal.{0}) ^ (ω : Ordinal)) ^ b * ω ^ l ≤ typeLT s := by
  induction b generalizing l s with
  | zero =>
    apply leafBound 0 _ _ l s h
    intro t ht
    rw [FreeCompletions] at ht
    rw [pow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
    exact ht.to_subtype
  | succ b ih =>
    apply leafBound (b+1) _ _ l s h
    intro t ht
    rw [FreeCompletions] at ht
    rw [pow_succ]
    apply (((isNormal_mul_right (pow_pos (opow_pos _ omega0_pos) b)).comp
      (isNormal_opow one_lt_omega0)).le_iff_forall_le isSuccLimit_omega0).mpr
    intro d hd
    obtain ⟨k,rfl⟩ := lt_omega0.mp hd
    obtain ⟨m,hm,u,hu,hfree⟩ := ht k
    change _ * ω ^ (k : Ordinal) ≤ _
    apply le_trans _ ((ih m u hfree).trans
      (monoBound (f := Set.inclusion hu) (fun _ _ hxy => hxy)))
    simpa only [opow_natCast] using
      (isNormal_mul_right (pow_pos (opow_pos (ω : Ordinal.{0}) omega0_pos) b)).monotone
        (opow_le_opow_right omega0_pos (Nat.cast_le.mpr hm))

-- The root needs only cofinally many branching sizes. Bounds at the completed
-- root therefore give the full height-two ordinal, including for sparse sizes.
end Erdos591Proof

namespace Erdos591Proof.HeightTwoGame

-- One tree is built in preorder. A marked leaf gives the other tree a turn.
inductive Script (A : Type) where
  | done (result : A)
  | architect (next : ℕ → Script A)
  | builder (next : ℕ → Script A)
  | cut (next : Script A)

namespace Script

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

def block (marked : Bool) : Script (Word ℕ) :=
  if marked then .architect fun n => node (n+1) leaf else node 0 leaf

def tree : Script (Word (Word ℕ)) := .architect fun n => node n block

-- Once the other tree has ended there can be no further oscillation cuts.
def finish {A L : Type} (p : Script A) (k : A → L) (bad : L) : LabelledGame L :=
  match p with
  | .done x => .terminal (k x)
  | .architect f => .architect fun n => (f n).finish k bad
  | .builder f => .builder fun n => (f n).finish k bad
  | .cut _ => .terminal bad

def untilCut {A L : Type} (p : Script A) (stop : A → LabelledGame L)
    (resume : Script A → LabelledGame L) : LabelledGame L :=
  match p with
  | .done x => stop x
  | .architect f => .architect fun n => (f n).untilCut stop resume
  | .builder f => .builder fun n => (f n).untilCut stop resume
  | .cut q => resume q

-- The Boolean is true exactly when the first tree supplies the last cell.
def interleave {A B : Type} (p : Script A) (q : Script B) :
    LabelledGame (Option (A × B × Bool)) :=
  match p with
  | .done x => q.finish (fun y => some (x,y,false)) none
  | .architect f => .architect fun n => (f n).interleave q
  | .builder f => .builder fun n => (f n).interleave q
  | .cut rest => q.untilCut
      (fun y => rest.finish (fun x => some (x,y,true)) none)
      (fun next => rest.interleave next)

end Script

-- The single clock controls all Builder moves across both trees, including
-- choices of arities and indices. Zero is excluded at the initial position.
def increasing {A : Type} (p : LabelledGame (Option A)) (last : ℕ) :
    LabelledGame (Option A) :=
  match p with
  | .terminal x => .terminal x
  | .architect f => .architect fun n => increasing (f n) last
  | .builder f => .builder fun n => if last < n then increasing (f n) n else .terminal none

abbrev Tree := Word (Word ℕ)

def game := increasing (Script.tree.interleave Script.tree) 0

def wins (G : SimpleGraph Tree) (inside : Bool) : Option (Tree × Tree × Bool) → Prop
  | none => False
  | some (x,y,b) => G.Adj x y ∧ b = inside

theorem dichotomy (G : SimpleGraph Tree) (H : Set ℕ) (hH : H.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
      ((∃ inside, (game.score (wins G inside)).outcome f true) ∨
        (game.score (fun l => ∃ b, wins G b l)).outcome f false) :=
  LabelledGame.finiteDichotomyWithin (wins G) game H hH

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def Cuts {A : Type} : Script A → A → ℕ → Prop
  | .done y, x, n => y = x ∧ n = 0
  | .architect f, x, n | .builder f, x, n => ∃ i, Cuts (f i) x n
  | .cut _, _, 0 => False
  | .cut p, x, n+1 => Cuts p x n

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

open Set Ordinal

-- A transcript lists the root arity, then each block arity followed by its
-- leaves. Histories are stored in reverse order for constant-time extension.
def tokens {A : Type} (emit : A → List ℕ) : (l : ℕ) → Tuple A l → List ℕ
  | 0, _ => []
  | l+1, t => emit (ofLex t).1 ++ tokens emit l (ofLex t).2

def blockTokens (w : Word ℕ) := w.len :: tokens (fun x => [x]) w.len w.letters

def transcript (w : Tree) := w.len :: tokens blockTokens w.len w.letters

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Set Ordinal Script

-- Forget the opponent, retaining the eventual quantifier on each Builder move.
def Force {A : Type} (f : ℕ → ℕ) (P : A → Prop) : Script A → Prop
  | .done x => P x
  | .architect t => ∃ n, Force f P (t n)
  | .builder t => ∀ᶠ k in atTop, Force f P (t (f k))
  | .cut p => Force f P p

theorem forceBind {A B : Type} (f : ℕ → ℕ) (P : B → Prop) (p : Script A)
    (g : A → Script B) :
    Force f P (p.bind g) ↔ Force f (fun x => Force f P (g x)) p := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih | builder t ih => simp only [Script.bind, Force, ih]

theorem forceConst {A : Type} (f : ℕ → ℕ) (p : Script A) (P : Prop) :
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

theorem childrenForce {A : Type} (f : ℕ → ℕ) (child : ℕ → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ i P, Force f P (child i) ↔ Q P)
    (n start : ℕ) (P : Tuple A n → Prop) :
    Force f P (children child n start) ↔ tupleQuantifier Q n P := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [children, forceBind, Force, ih, hc, tupleQuantifier]

theorem nodeForce {A : Type} (f : ℕ → ℕ) (child : Bool → Script A)
    (Q : (A → Prop) → Prop) (hc : ∀ b P, Force f P (child b) ↔ Q P)
    (d : ℕ) (P : Word A → Prop) :
    Force f P (node d child) ↔ wordQuantifier f Q P := by
  unfold node
  rw [forceBind]
  simp only [Force, forceBind, childrenForce f _ Q (fun i => hc _), forceConst,
    wordQuantifier]

def leafQuantifier (f : ℕ → ℕ) (P : ℕ → Prop) := ∀ᶠ i in atTop, P (f i)

theorem treeForce (f : ℕ → ℕ) (P : Tree → Prop) :
    Force f P tree ↔ wordQuantifier f (wordQuantifier f (leafQuantifier f)) P := by
  have hLeaf (b : Bool) (Q : ℕ → Prop) : Force f Q (leaf b) ↔ leafQuantifier f Q := by
    cases b <;> rfl
  have hBlock (b : Bool) (Q : Word ℕ → Prop) :
      Force f Q (block b) ↔ wordQuantifier f (leafQuantifier f) Q := by
    cases b <;> simp [block, Force, nodeForce f leaf _ hLeaf]
  simp [tree, Force, nodeForce f block _ hBlock]

theorem tupleQuantifierBound {A : Type} [LinearOrder A] [WellFoundedLT A]
    (Q : (A → Prop) → Prop) (a : Ordinal.{0})
    (hq : ∀ P, Q P → a ≤ typeLT {x : A // P x}) (n : ℕ) (P : Tuple A n → Prop)
    (hP : tupleQuantifier Q n P) : a ^ n ≤ typeLT {x // P x} := by
  induction n with
  | zero =>
    rw [pow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
    exact ⟨⟨PUnit.unit,hP⟩⟩
  | succ n ih =>
    let row (x : A) (y : Tuple A n) := P (toLex (x,y))
    let I := {x : A // tupleQuantifier Q n (row x)}
    have hi : a ≤ typeLT I := hq _ hP
    obtain ⟨g,hg⟩ := fit ((type_toType a).le.trans hi)
    have emb (i : a.ToType) := fit ((type_toType (a^n)).le.trans (ih (row (g i).val) (g i).property))
    choose e he using emb
    let z (p : a.ToType ×ₗ (a^n).ToType) : {x // P x} :=
      ⟨toLex ((g (ofLex p).1).val,(e (ofLex p).1 (ofLex p).2).val),(e _ _).property⟩
    have hz : StrictMono z := by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      rcases Prod.Lex.lt_iff.mp h with hl | ⟨rfl,hr⟩
      · exact Prod.Lex.left _ _ (hg hl)
      · exact Prod.Lex.right _ (he i hr)
    simpa only [lexProductType,type_toType,pow_succ] using monoBound hz

theorem wordQuantifierBound {A : Type} [LinearOrder A] [WellFoundedLT A]
    [Fact (2 ≤ typeLT A)] (f : ℕ → ℕ) (hf : StrictMono f)
    (Q : (A → Prop) → Prop) (a : Ordinal.{0}) (ha : 1 < a)
    (hq : ∀ P, Q P → a ≤ typeLT {x : A // P x}) (P : Word A → Prop)
    (hP : wordQuantifier f Q P) : a ^ (ω : Ordinal) ≤ typeLT {x // P x} := by
  apply (leOmegaPower ha).mpr
  intro n
  obtain ⟨i,hi,hbig⟩ := (hP.and (eventually_ge_atTop n)).exists
  let g (x : {x : Tuple A (f i) // P ⟨f i,x⟩}) : {x // P x} := ⟨⟨f i,x.val⟩,x.property⟩
  have hg : StrictMono g := fun _ _ h => (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,h⟩)
  have ht := (tupleQuantifierBound Q a hq (f i) _ hi).trans (monoBound hg)
  apply le_trans _ ht
  rw [← opow_natCast, ← opow_natCast]
  exact opow_le_opow_right ha.pos (Nat.cast_le.mpr (hbig.trans (hf.id_le i)))

theorem treeForceOrderType (f : ℕ → ℕ) (hf : StrictMono f) (P : Tree → Prop)
    (hP : Force f P tree) : typeLT {x // P x} = (ω : Ordinal.{0}) ^ ω ^ 2 := by
  apply le_antisymm
  · rw [← heightTwoOrderType]
    exact monoBound (f := (Subtype.val : {x // P x} → Tree)) (fun _ _ h => h)
  · rw [sq, opow_mul]
    apply wordQuantifierBound f hf _ _ (one_lt_opow.mpr ⟨one_lt_omega0,omega0_ne_zero⟩) _
      P ((treeForce f P).mp hP)
    apply wordQuantifierBound f hf _ _ one_lt_omega0
    intro R hR
    obtain ⟨k,hk⟩ := eventually_atTop.mp hR
    let g (i : ℕ) : {x // R x} := ⟨f (k+i), hk _ (Nat.le_add_right k i)⟩
    have hg : StrictMono g := fun _ _ h => hf (Nat.add_lt_add_left h k)
    simpa only [type_nat_lt] using monoBound hg

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script Set Ordinal

theorem finishForce {A L : Type} (p : Script A) (k : A → Option L)
    (P : Option L → Prop) (hb : ¬ P none) (f : ℕ → ℕ) (last : ℕ)
    (h : ((increasing (p.finish k none) last).score P).outcome f true) :
    Force f (fun x => P (k x)) p := by
  induction p generalizing last with
  | done => exact h
  | cut => exact False.elim (hb h)
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i last hi⟩
  | builder t ih =>
    change ∀ᶠ i in atTop, ((if last < f i then increasing ((t (f i)).finish k none) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h] with i hi
    split at hi
    · exact ih _ _ hi
    · exact False.elim (hb hi)

def NoCuts {A : Type} : Script A → Prop
  | .done _ => True
  | .cut _ => False
  | .builder t | .architect t => ∀ i, NoCuts (t i)

theorem noCutsBind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : NoCuts p) (hk : ∀ x, NoCuts (k x)) : NoCuts (p.bind k) := by
  induction p with
  | done x => exact hk x
  | cut => exact hp.elim
  | architect t ih | builder t ih => exact fun i => ih i (hp i)

theorem noCutsChildren {A : Type} (child : ℕ → Script A)
    (h : ∀ i, NoCuts (child i)) (n start : ℕ) : NoCuts (children child n start) := by
  induction n generalizing start with
  | zero => trivial
  | succ n ih =>
    exact noCutsBind _ _ (h start) fun _ => noCutsBind _ _ (ih _) fun _ => trivial

theorem noCutsNode {A : Type} (child : Bool → Script A) (hc : NoCuts (child false)) :
    NoCuts (node 0 child) := by
  intro total
  apply noCutsBind
  · apply noCutsChildren
    intro i
    simpa using hc
  · intro x
    trivial

theorem noCutsFirst {A B : Type} (p : Script A) (q : Script B)
    (hp : NoCuts p) (P : Option (A × B × Bool) → Prop) (hb : ¬ P none)
    (f : ℕ → ℕ) (last : ℕ) (h : ((increasing (p.interleave q) last).score P).outcome f true) :
    Force f (fun x => Force f (fun y => P (some (x,y,false))) q) p := by
  induction p generalizing last with
  | done x => exact finishForce q _ P hb f last h
  | cut => exact hp.elim
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i (hp i) last hi⟩
  | builder t ih =>
    change ∀ᶠ i in atTop, ((if last < f i then increasing ((t (f i)).interleave q) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h] with i hi
    split at hi
    · exact ih _ (hp _) _ hi
    · exact False.elim (hb hi)

theorem forceWitness {A : Type} (f : ℕ → ℕ) (P : A → Prop) (p : Script A)
    (h : Force f P p) : ∃ x, P x := by
  induction p with
  | done x => exact ⟨x,h⟩
  | cut p ih => exact ih h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih i hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    exact ih _ hi

def Compatible {A : Type} (Q : (A → Prop) → Prop) :=
  ∀ P R, Q P → Q R → ∃ x, P x ∧ R x

theorem zeroOpeningNeighborhood (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (inside : Bool)
    (h : ((increasing ((node 0 block).interleave tree) 0).score (wins G inside)).outcome f true) :
    ∃ x, typeLT (G.neighborSet x) = (ω : Ordinal.{0}) ^ ω ^ 2 := by
  have hp : NoCuts (node 0 block) := noCutsNode _ (noCutsNode leaf (fun _ => trivial))
  obtain ⟨x,hh⟩ := forceWitness _ _ _ (noCutsFirst _ _ hp _ id f 0 h)
  have bound := treeForceOrderType f hf _ hh
  refine ⟨x,le_antisymm ?_ ?_⟩
  · rw [← heightTwoOrderType]
    exact monoBound (f := (Subtype.val : G.neighborSet x → Tree)) (fun _ _ hxy => hxy)
  · rw [← bound]
    exact monoBound (f := fun y => (⟨y.val,y.property.1⟩ : G.neighborSet x))
      (fun _ _ hxy => hxy)

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Ordinal Cardinal Set Script

def IndependentCopy (G : SimpleGraph Tree) :=
  ∃ e : Tree → Tree, StrictMono e ∧ ∀ x y, ¬ G.Adj (e x) (e y)

theorem copyOfNeighborhood (G : SimpleGraph Tree) (hg : G.CliqueFree 3) {v : Tree}
    (h : typeLT (G.neighborSet v) = (ω : Ordinal.{0}) ^ ω ^ 2) : IndependentCopy G := by
  obtain ⟨f,hf⟩ := fit (heightTwoOrderType.trans h.symm).le
  refine ⟨fun x => (f x).val,fun _ _ hxy => hf hxy,?_⟩
  intro x y hxy
  exact G.isIndepSet_neighborSet_of_triangleFree hg v (f x).property (f y).property
    (G.ne_of_adj hxy) hxy

-- After the opening dichotomy only an opening with at least one cut and the
-- all-Builder case require joint constructions on more than one tree.
theorem openingCases (G : SimpleGraph Tree) (hg : G.CliqueFree 3) :
    IndependentCopy G ∨ ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∃ d inside, ((increasing ((node (d+1) block).interleave tree) 0).score
          (wins G inside)).outcome f true) ∨
       (game.score (fun l => ∃ b, wins G b l)).outcome f false) := by
  obtain ⟨f,hf,_,h⟩ := dichotomy G univ Set.infinite_univ
  rcases h with ⟨inside,hw⟩ | h
  · obtain ⟨d,hd⟩ := hw
    cases d with
    | zero =>
      obtain ⟨x,hx⟩ := zeroOpeningNeighborhood G f hf inside hd
      exact Or.inl (copyOfNeighborhood G hg hx)
    | succ d => exact Or.inr ⟨f,hf,Or.inl ⟨d,inside,hd⟩⟩
  · exact Or.inr ⟨f,hf,Or.inr h⟩

universe u

theorem ordinalRamseyOfLevelGraphs
    (ind : ∀ G : SimpleGraph Tree, G.CliqueFree 3 →
      (∀ x y : Tree, x.len = y.len → ¬ G.Adj x y) → IndependentCopy G) :
    OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ω ^ 2) (ω ^ ω ^ 2) 3 := by
  intro red blue comp
  obtain hb | ⟨e,he,hsame⟩ := homogeneousOrdinalLevels red blue comp
  · exact Or.inr hb
  classical
  by_cases hfree : blue.CliqueFree 3
  · let G := blue.comap e
    have free : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hfree {e x,e y,e z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
    have lev (x y : Tree) (h : x.len = y.len) (hadj : G.Adj x y) : False := by
      have hr := hsame x y (G.ne_of_adj hadj) h
      have hb : (red ⊓ blue).Adj (e x) (e y) := ⟨hr,hadj⟩
      rw [comp.disjoint.eq_bot] at hb
      exact hb
    obtain ⟨g,hg,hi⟩ := ind G free lev
    let f (z : ULift.{u} Tree) := e (g z.down)
    have hf : StrictMono f := fun _ _ h => he (hg h)
    refine Or.inl ⟨range f,?_,?_⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
      have ht : (red ⊔ blue).Adj (f x) (f y) := by
        rw [comp.codisjoint.eq_top]
        exact hxy
      exact ht.resolve_right (hi x.down y.down)
    · let iso : ULift.{u} Tree ≃o range f :=
        { toEquiv := Equiv.ofBijective (fun z => ⟨f z,z,rfl⟩)
            ⟨fun _ _ h => hf.injective (congrArg Subtype.val h),
             fun ⟨_,z,h⟩ => ⟨z,Subtype.ext h⟩⟩
          map_rel_iff' := fun {_ _} => hf.le_iff_le }
      exact iso.symm.ordinalType_congr.trans liftedHeightTwoOrderType
  · change ¬ ∀ s, ¬ blue.IsNClique 3 s at hfree
    push Not at hfree
    obtain ⟨s,hs⟩ := hfree
    exact Or.inr ⟨(s : Set _),hs.1,by simp [hs.2]⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.PairGame
open Filter

-- The Architect uses a witness at winning positions. The Builder can be given
-- an explicit cutoff at every history, shared by any construction revisiting
-- that history. Histories list actual moves in chronological order.
structure Policy where
  action : List ℕ → ℕ
  cutoff : List ℕ → ℕ

def Plays (g : PairGame) (f : ℕ → ℕ) (win : Bool) (policy : Policy) :
    List ℕ → List ℕ → Prop
  | _, [] => True
  | past, n :: ns =>
    (match g.position past with
      | .terminal _ => False
      | .architect _ => win = true → n = policy.action past
      | .builder _ => ∃ k ≥ policy.cutoff past, f k = n) ∧
    Plays g f win policy (past ++ [n]) ns

theorem position_append (g : PairGame) (p s : List ℕ) :
    g.position (p ++ s) = (g.position p).position s := by
  induction p generalizing g with
  | nil => rfl
  | cons n p ih => exact ih (g.child n)

theorem policyOfOutcome (g : PairGame) (f : ℕ → ℕ) (win : Bool)
    (h : g.outcome f win) :
    ∃ policy, ∀ moves, Plays g f win policy [] moves →
      (g.position moves).outcome f win := by
  classical
  let pick (p : List ℕ) (n : ℕ) :=
    ((g.position p).child n).outcome f true
  let action (p : List ℕ) := if hp : ∃ n, pick p n then hp.choose else 0
  let safe (p : List ℕ) (k : ℕ) :=
    ∀ i ≥ k, ((g.position p).child (f i)).outcome f win
  let cutoff (p : List ℕ) := if hp : ∃ k, safe p k then hp.choose else 0
  let policy : Policy := ⟨action,cutoff⟩
  have step (past : List ℕ) (n : ℕ) (hv : (g.position past).outcome f win)
      (hm : match g.position past with
        | .terminal _ => False
        | .architect _ => win = true → n = policy.action past
        | .builder _ => ∃ k ≥ policy.cutoff past, f k = n) :
      (g.position (past ++ [n])).outcome f win := by
    rw [position_append]
    change ((g.position past).child n).outcome f win
    cases he : g.position past with
    | terminal q => simp [he] at hm
    | architect t =>
      rw [he] at hv hm
      cases win with
      | false => exact hv n
      | true =>
        have hex : ∃ j, pick past j := by simpa [pick, he, child, outcome] using hv
        have hw := hex.choose_spec
        have ha : policy.action past = hex.choose := dif_pos hex
        rw [hm rfl,ha]
        simpa only [pick,he,child] using hw
    | builder t =>
      rw [he] at hv hm
      obtain ⟨k,hk,rfl⟩ := hm
      have hex : ∃ j, safe past j := by
        simpa only [safe, he, child] using eventually_atTop.mp hv
      have hc : policy.cutoff past = hex.choose := dif_pos hex
      rw [hc] at hk
      simpa only [safe,he,child] using hex.choose_spec k hk
  have loop (s p : List ℕ) (hp : (g.position p).outcome f win)
      (hs : Plays g f win policy p s) : (g.position (p ++ s)).outcome f win := by
    induction s generalizing p with
    | nil => simpa using hp
    | cons n ns ih =>
      obtain ⟨hm,hr⟩ := hs
      simpa [List.append_assoc] using ih (p ++ [n]) (step p n hp hm) hr
  exact ⟨policy,fun s hs => loop s [] h hs⟩

end Erdos591Proof.PairGame
