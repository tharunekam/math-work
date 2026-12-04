/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart8


namespace Erdos591Proof.HeightTwoGame
open Script

-- Each endpoint keeps its own chronological Architect moves. For a full
-- tree these are precisely its root count and the leaf count minus one at
-- each marked block.
def markCounts {A : Type} (p : Script A) (past : List ℕ) : Script (List ℕ × A) :=
  match p with
  | .done x => .done (past,x)
  | .architect t => .architect fun n => markCounts (t n) (past ++ [n])
  | .builder t => .builder fun n => markCounts (t n) past
  | .cut t => .cut (markCounts t past)

theorem mapFinishCounts {A B C : Type} (p : Script A) (past : List ℕ)
    (k : List ℕ × A → B) (g : B → C) (f : A → C) (bad : B)
    (he : ∀ ns x, g (k (ns,x)) = f x) :
    ((markCounts p past).finish k bad).mapLabel g = p.finish f (g bad) := by
  induction p generalizing past with
  | done x => exact congrArg LabelledGame.terminal (he past x)
  | cut => rfl
  | architect t ih => exact congrArg LabelledGame.architect (funext fun n => ih n _)
  | builder t ih => exact congrArg LabelledGame.builder (funext fun n => ih n _)

def forgetCounts {A B : Type} : Option ((List ℕ × A) × (List ℕ × B) × Bool) →
    Option (A × B × Bool)
  | none => none
  | some (x,y,b) => some (x.2,y.2,b)

theorem interleaveCounts {A B : Type} (p : Script A) (q : Script B) (s t : List ℕ) :
    ((markCounts p s).interleave (markCounts q t)).mapLabel forgetCounts = p.interleave q := by
  induction p generalizing q s t with
  | done x =>
    exact mapFinishCounts q t _ _ _ _ (fun _ _ => rfl)
  | architect p ih => exact congrArg LabelledGame.architect (funext fun n => ih n _ _ _)
  | builder p ih => exact congrArg LabelledGame.builder (funext fun n => ih n _ _ _)
  | cut p ih =>
    induction q generalizing t with
    | done y => exact mapFinishCounts p s _ _ _ _ (fun _ _ => rfl)
    | cut q => exact ih q s t
    | architect q hq => exact congrArg LabelledGame.architect (funext fun n => hq n _)
    | builder q hq => exact congrArg LabelledGame.builder (funext fun n => hq n _)

theorem mapIncreasing {A B : Type} (f : Option A → Option B) (hf : f none = none)
    (p : LabelledGame (Option A)) (last : ℕ) :
    (increasing p last).mapLabel f = increasing (p.mapLabel f) last := by
  induction p generalizing last with
  | terminal => rfl
  | architect t ih => exact congrArg LabelledGame.architect (funext fun n => ih n last)
  | builder t ih =>
    apply congrArg LabelledGame.builder
    funext n
    change (if last < n then increasing (t n) n else LabelledGame.terminal none).mapLabel f = _
    by_cases hn : last < n
    · simpa [hn,increasing,LabelledGame.mapLabel] using ih n n
    · simp [hn,LabelledGame.mapLabel,hf]

-- The statistic can be chosen after fixing the first tree's initial leaf
-- count, even while the second tree has not made a single move.
theorem predictOpponentCounts {A B C : Type} [Finite C]
    (p : Script A) (q : Script B) (s t : List ℕ) (last : ℕ)
    (P : Option (A × B × Bool) → Prop)
    (stat : Option ((List ℕ × A) × (List ℕ × B) × Bool) → C) (f : ℕ → ℕ)
    (win : ((increasing (p.interleave q) last).score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c,
      ((increasing ((markCounts p s).interleave (markCounts q t)) last).score
        (fun z => P (forgetCounts z) ∧ stat z = c)).outcome (f ∘ g) true := by
  let raw := (markCounts p s).interleave (markCounts q t)
  apply LabelledGame.predictFiniteLabel (increasing raw last) (P ∘ forgetCounts) stat f
  rw [← LabelledGame.scoreMapLabel,mapIncreasing forgetCounts rfl,show raw = _ from rfl,
    interleaveCounts]
  exact win

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- The zero-based cut k occurs after s cuts in j earlier marked blocks.
-- Each entry n in this list represents n+1 leaves, as in Script.block.
def cutPivot (k : ℕ) (ds : List ℕ) : ℕ × ℕ :=
  match ds with
  | [] => (0,0)
  | d :: rest =>
    if k ≤ d then (0,0) else
      let (j,s) := cutPivot (k-(d+1)) rest
      (j+1,s+(d+1))

theorem pivotBounds (k : ℕ) (ds : List ℕ) :
    (cutPivot k ds).1 ≤ (cutPivot k ds).2 ∧ (cutPivot k ds).2 ≤ k := by
  induction ds generalizing k with
  | nil => exact ⟨le_rfl,Nat.zero_le _⟩
  | cons d ds ih =>
    by_cases h : k ≤ d
    · simp [cutPivot,h]
    · obtain ⟨hj,hs⟩ := ih (k-(d+1))
      simp only [cutPivot,if_neg h]
      omega

theorem cutPivotSpec (ds : List ℕ) (k : ℕ) (hk : k < (ds.map (· + 1)).sum) :
    ∃ pre d tail, ds = pre ++ d :: tail ∧ cutPivot k ds = (pre.length,(pre.map (· + 1)).sum) ∧
      (pre.map (· + 1)).sum ≤ k ∧ k < (pre.map (· + 1)).sum + (d+1) := by
  induction ds generalizing k with
  | nil => simp at hk
  | cons d ds ih =>
    by_cases h : k ≤ d
    · exact ⟨[],d,ds,rfl,by simp [cutPivot,h],Nat.zero_le _,by simpa using Nat.lt_succ_of_le h⟩
    · simp only [List.map_cons,List.sum_cons] at hk
      obtain ⟨pre,e,tail,he,hp,hl,hu⟩ := ih (k-(d+1)) (by omega)
      refine ⟨d::pre,e,tail,congrArg (List.cons d) he,?_,?_,?_⟩
      · simp [cutPivot,h,hp,Nat.add_comm]
      · simp only [List.map_cons,List.sum_cons]
        omega
      · simp only [List.map_cons,List.sum_cons]
        omega

def opponentPivot {A : Type} (k : ℕ) (z : Option ((List ℕ × A) × (List ℕ × Tree) × Bool)) :
    Fin (k+1) × Fin (k+1) :=
  let ds := (z.map (fun w => w.2.1.1.tail)).getD []
  let p := cutPivot k ds
  let h := pivotBounds k ds
  (⟨p.1,Nat.lt_succ_of_le (h.1.trans h.2)⟩,⟨p.2,Nat.lt_succ_of_le h.2⟩)

theorem predictInsidePivot (G : SimpleGraph Tree) (f : ℕ → ℕ) (p : Script Tree)
    (last k : ℕ)
    (h : ((increasing (p.interleave Script.tree) last).score (wins G true)).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ pivot,
      ((increasing ((markCounts p []).interleave (markCounts Script.tree [])) last).score
        (fun z => wins G true (forgetCounts z) ∧ opponentPivot k z = pivot)).outcome (f ∘ g) true :=
  predictOpponentCounts p Script.tree [] [] last (wins G true) (opponentPivot k) f h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- The one-tree quantifier is independent of the arity chosen at each
-- Architect turn. This must hold at residual positions as well as the root.
def Neutral {A : Type} (f : ℕ → ℕ) : Script A → Prop
  | .done _ => True
  | .builder t => ∀ n, Neutral f (t n)
  | .cut p => Neutral f p
  | .architect t => (∀ n, Neutral f (t n)) ∧
      ∀ n P, Force f P (t n) ↔ Force f P (t 0)

theorem neutralBind {A B : Type} (f : ℕ → ℕ) (p : Script A) (k : A → Script B)
    (hp : Neutral f p) (hk : ∀ x, Neutral f (k x)) : Neutral f (p.bind k) := by
  induction p with
  | done x => exact hk x
  | cut p ih => exact ih hp
  | builder t ih => exact fun n => ih n (hp n)
  | architect t ih =>
    refine ⟨fun n => ih n (hp.1 n),fun n P => ?_⟩
    change Force f P ((t n).bind k) ↔ Force f P ((t 0).bind k)
    rw [forceBind, forceBind]
    exact hp.2 n _

theorem neutralChildren {A : Type} (f : ℕ → ℕ) (t : ℕ → Script A)
    (ht : ∀ i, Neutral f (t i)) (n i : ℕ) : Neutral f (children t n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact neutralBind _ _ _ (ht i) fun _ => neutralBind _ _ _ (ih _) fun _ => trivial

theorem neutralIndices (f : ℕ → ℕ) (n : ℕ) : Neutral f (indices n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact fun _ => neutralBind _ _ _ ih fun _ => trivial

theorem neutralNode {A : Type} (f : ℕ → ℕ) (t : Bool → Script A)
    (ht : ∀ b, Neutral f (t b)) (n : ℕ) : Neutral f (node n t) := by
  apply neutralBind _ _ _ (neutralIndices f n)
  intro m total
  exact neutralBind _ _ _ (neutralChildren _ _ (fun _ => ht _) _ _) fun _ => trivial

theorem neutralBlock (f : ℕ → ℕ) (b : Bool) : Neutral f (block b) := by
  have hl (c : Bool) : Neutral f (leaf c) := by cases c <;> exact fun _ => trivial
  have hq (c : Bool) (P : ℕ → Prop) : Force f P (leaf c) ↔ leafQuantifier f P := by
    cases c <;> rfl
  cases b with
  | false => exact neutralNode _ _ hl 0
  | true =>
    refine ⟨fun n => neutralNode _ _ hl _, fun n P => ?_⟩
    exact (nodeForce f leaf _ hq _ P).trans (nodeForce f leaf _ hq _ P).symm

theorem neutralCompatible {A : Type} (p : Script A) (f : ℕ → ℕ)
    (h : Neutral f p) : Compatible (fun P => Force f P p) := by
  intro P Q hP hQ
  induction p with
  | done x => exact ⟨x,hP,hQ⟩
  | cut p ih => exact ih h hP hQ
  | builder t ih =>
    obtain ⟨k,hk,hk'⟩ := (hP.and hQ).exists
    exact ih _ (h _) hk hk'
  | architect t ih =>
    obtain ⟨n,hn⟩ := hP
    obtain ⟨m,hm⟩ := hQ
    exact ih 0 (h.1 _) ((h.2 n P).mp hn) ((h.2 m Q).mp hm)

theorem noCutsRight {A B : Type} (p : Script A) (q : Script B)
    (hq : NoCuts q) (P : Option (A × B × Bool) → Prop) (hb : ¬ P none)
    (f : ℕ → ℕ) (last : ℕ)
    (win : ((increasing ((cut p).interleave q) last).score P).outcome f true) :
    Force f (fun y => Force f (fun x => P (some (x,y,true))) p) q := by
  induction q generalizing last with
  | done y => exact finishForce _ _ _ hb _ _ win
  | cut => exact hq.elim
  | architect t ih =>
    obtain ⟨i,hi⟩ := win
    exact ⟨i,ih i (hq i) _ hi⟩
  | builder t ih =>
    change ∀ᶠ k in atTop, ((if last < f k then increasing ((cut p).interleave
      (t (f k))) (f k) else LabelledGame.terminal none).score P).outcome f true at win
    apply win.mono
    intro k hk
    split at hk
    · exact ih _ (hq _) _ hk
    · exact (hb hk).elim

-- Under triangle-freeness Architect can be required to mark at least one
-- block of the second tree, even when the choice depends on the first tree.
def positiveTree : Script Tree := .architect fun r => node (r+1) block

theorem positiveReplyOrTriangle (G : SimpleGraph Tree) (f : ℕ → ℕ) (d : ℕ) (b : Bool)
    (h : ((increasing ((node d block).interleave tree) 0).score (wins G b)).outcome f true) :
    (∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨
    ((increasing ((node d block).interleave positiveTree) 0).score (wins G b)).outcome f true := by
  by_cases tri : ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
  · exact Or.inl tri
  right
  have win : (game.score (wins G b)).outcome f true := ⟨d,h⟩
  suffices aux : ∀ (p : Script Tree) (last : ℕ), Neutral f p →
      ((increasing (p.interleave tree) last).score (wins G b)).outcome f true →
      ((increasing (p.interleave positiveTree) last).score (wins G b)).outcome f true from
    aux _ _ (neutralNode _ _ (neutralBlock _) _) h
  intro p
  induction p with
  | done x =>
    intro last _ ⟨r,hr⟩
    cases r with
    | succ r => exact ⟨r,hr⟩
    | zero =>
      let good (y : Tree) := wins G b (some (x,y,false))
      have hg : Force f good tree := ⟨0,finishForce _ _ (wins G b) id f last hr⟩
      obtain ⟨y,z,hy,hz,hyz⟩ := winningEdgeWithin G f b win good good hg hg
      exact (tri ⟨x,y,z,hy.1,hz.1,hyz⟩).elim
  | architect t ih =>
    intro last hp ⟨n,hn⟩
    exact ⟨n,ih n last (hp.1 n) hn⟩
  | builder t ih =>
    intro last hp hw
    change ∀ᶠ k in atTop, ((if last < f k then increasing ((t (f k)).interleave tree) (f k)
      else LabelledGame.terminal none).score (wins G b)).outcome f true at hw
    change ∀ᶠ k in atTop, ((if last < f k then increasing ((t (f k)).interleave positiveTree) (f k)
      else LabelledGame.terminal none).score (wins G b)).outcome f true
    filter_upwards [hw] with k hk
    by_cases hl : last < f k
    · rw [if_pos hl] at hk ⊢
      exact ih _ _ (hp _) hk
    · simpa only [if_neg hl] using hk
  | cut p =>
    intro last hp ⟨r,hr⟩
    cases r with
    | succ r => exact ⟨r,hr⟩
    | zero =>
      let good (y : Tree) := Force f (fun x => wins G b (some (x,y,true))) p
      have hg : Force f good tree := ⟨0,noCutsRight p (node 0 block)
        (noCutsNode _ (noCutsNode leaf (fun _ => trivial))) (wins G b) id f last hr⟩
      obtain ⟨y,z,hy,hz,hyz⟩ := winningEdgeWithin G f b win good good hg hg
      obtain ⟨x,hxy,hxz⟩ := neutralCompatible p f hp _ _ hy hz
      exact (tri ⟨x,y,z,hxy.1,hxz.1,hyz⟩).elim

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

theorem bindAssocScript {A B C : Type} (p : Script A) (k : A → Script B)
    (h : B → Script C) : (p.bind k).bind h = p.bind (fun x => (k x).bind h) := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | builder p ih => exact congrArg builder (funext ih)
  | architect p ih => exact congrArg architect (funext ih)

def Allocate (f : ℕ → ℕ) : ℕ → (List ℕ → ℕ → Prop) → Prop
  | 0, K => ∀ᶠ i in atTop, K [] (f i)
  | n+1, K => ∀ᶠ i in atTop, Allocate f n (fun ms => K (f i :: ms))

-- This applies on either side of a hand-off. The continuation can include
-- all other positions in play and the clock of the game reading this header.
theorem allocateIndices {A : Type} (f : ℕ → ℕ) (live : Script A → ℕ → Prop)
    (step : ∀ t last, live (.builder t) last → ∀ᶠ i in atTop, live (t (f i)) (f i))
    (n : ℕ) (k : List ℕ → ℕ → Script A) (last : ℕ)
    (h : live ((indices n).bind (fun ms => .builder (k ms))) last) :
    Allocate f n (fun ms total => live (k ms total) total) := by
  induction n generalizing k last with
  | zero => exact step _ _ h
  | succ n ih =>
    apply (step _ _ h).mono
    intro i hi
    apply ih (fun ms => k (f i :: ms)) (f i)
    simpa only [bindAssocScript, Script.bind] using hi

inductive HeaderReader where
  | first | second | both

def HeaderReader.reads : HeaderReader → Bool → Bool
  | .first, b => !b
  | .second, b => b
  | .both, _ => true

def headerCount (b : Bool) (plan : List HeaderReader) : ℕ :=
  (plan.filter (fun r => r.reads b)).length

def headerIndices (b : Bool) (xs : List (HeaderReader × ℕ)) : List ℕ :=
  (xs.filter (fun p => p.1.reads b)).map Prod.snd

theorem mergeAllocations (f : ℕ → ℕ) (hf : StrictMono f) (plan : List HeaderReader)
    (P Q : List ℕ → ℕ → Prop) (hp : Allocate f (headerCount false plan) P)
    (hq : Allocate f (headerCount true plan) Q) (floor : ℕ) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = plan ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      P (headerIndices false xs) total ∧ Q (headerIndices true xs) total := by
  have fresh (a : ℕ) : ∀ᶠ i in atTop, a < f i :=
    (eventually_gt_atTop a).mono fun i h => h.trans_le (hf.id_le i)
  induction plan generalizing P Q floor with
  | nil =>
    obtain ⟨i,hi,hi',hfresh⟩ := (hp.and (hq.and (fresh floor))).exists
    exact ⟨[],f i,rfl,by simpa using hfresh,hi,hi'⟩
  | cons r rs ih =>
    have consStep (v : ℕ) (hv : floor < v) (xs : List (HeaderReader × ℕ)) (t : ℕ)
        (h : (v :: (xs.map Prod.snd ++ [t])).Pairwise (· < ·)) :
        (floor :: (((r,v)::xs).map Prod.snd ++ [t])).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x hx
      change x ∈ v :: (xs.map Prod.snd ++ [t]) at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hv.trans ((List.pairwise_cons.mp h).1 x hx)
    cases r with
    | first =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      obtain ⟨i,hi,hl⟩ := (hp.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hq (f i)
      exact ⟨(.first,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | second =>
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hl⟩ := (hq.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hp hi (f i)
      exact ⟨(.second,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | both =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hi',hl⟩ := (hp.and (hq.and (fresh floor))).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hi' (f i)
      exact ⟨(.both,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩

def nodeBody {A : Type} (child : Bool → Script A) (ms : List ℕ) (total : ℕ) :
    Script (Word A) :=
  (children (fun i => child (decide (i ∈ ms))) total 1).bind fun xs => .done ⟨total,xs⟩

-- A plan can separate the two sets of indices, share just one of them,
-- or interleave them. Both residual games contain the same physical arity.
theorem synchronizeNodes {A : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (plan : List HeaderReader) (t u : Bool → Script A)
    (L R : Script (Word A) → ℕ → Prop)
    (stepL : ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i))
    (stepR : ∀ t last, R (.builder t) last → ∀ᶠ i in atTop, R (t (f i)) (f i))
    (a b floor : ℕ) (hl : L (node (headerCount false plan) t) a)
    (hr : R (node (headerCount true plan) u) b) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = plan ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      L (nodeBody t (headerIndices false xs) total) total ∧
      R (nodeBody u (headerIndices true xs) total) total := by
  exact mergeAllocations _ hf _ _ _ (allocateIndices _ L stepL _ (nodeBody t) a hl)
    (allocateIndices _ R stepR _ (nodeBody u) b hr) floor

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- While a common unmarked portion of a tree is being filled, the two
-- continuations can impose entirely different lower bounds at each move.
theorem synchronizePlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Script A) (hp : Plain p) (k : A → Script B) (l : A → Script C)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i))
    (stepR : ∀ t last, R (.builder t) last → ∀ᶠ i in atTop, R (t (f i)) (f i))
    (a b floor : ℕ) (hl : L (p.bind k) a) (hr : R (p.bind l) b) :
    ∃ (x : A) (last : Option ℕ), (∀ v ∈ last, floor < v) ∧
      L (k x) (last.getD a) ∧ R (l x) (last.getD b) := by
  induction p generalizing a b floor with
  | done x => exact ⟨x,none,by simp,hl,hr⟩
  | architect | cut => exact hp.elim
  | builder t ih =>
    have fresh : ∀ᶠ i in atTop, floor < f i :=
      (eventually_gt_atTop floor).mono fun i hi => hi.trans_le (hf.id_le i)
    obtain ⟨i,hi,hi',hv⟩ := ((stepL _ a hl).and ((stepR _ b hr).and fresh)).exists
    obtain ⟨x,opt,hs,hx,hx'⟩ := ih (f i) (hp _) (f i) (f i) (f i) hi hi'
    cases opt with
    | none => exact ⟨x,some (f i),by simpa using hv,hx,hx'⟩
    | some v =>
      have bound := hv.trans (hs v rfl)
      exact ⟨x,some v,by simpa using bound,hx,hx'⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def OneCut {A : Type} : Script A → Prop
  | .done _ => True
  | .cut p => Plain p
  | .builder t | .architect t => ∀ n, OneCut (t n)

theorem plainBind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ x, Plain (k x)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun n => ih n (hp n)
  | cut | architect => exact hp.elim

theorem plainChildren {A : Type} (c : ℕ → Script A) (n i : ℕ)
    (h : ∀ j ≥ i, Plain (c j)) : Plain (children c n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact plainBind _ _ (h i le_rfl) fun _ =>
      plainBind _ _ (ih _ (fun _ hj => h _ (by omega))) fun _ => trivial

theorem plainBeforeOne {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ x, OneCut (k x)) : OneCut (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun n => ih n (hp n)
  | cut | architect => exact hp.elim

theorem oneOfPlain {A : Type} (p : Script A) (hp : Plain p) : OneCut p := by
  induction p with
  | done => trivial
  | cut | architect => exact hp.elim
  | builder t ih => exact fun n => ih n (hp n)

theorem oneBeforePlain {A B : Type} (p : Script A) (k : A → Script B)
    (hp : OneCut p) (hk : ∀ x, Plain (k x)) : OneCut (p.bind k) := by
  induction p with
  | done x => exact oneOfPlain _ (hk x)
  | cut p => exact plainBind _ _ hp hk
  | builder t ih | architect t ih => exact fun n => ih n (hp n)

theorem plainZeroNode {A : Type} (t : Bool → Script A) (h : Plain (t false)) :
    Plain (node 0 t) := by
  intro total
  exact plainBind _ _ (plainChildren _ _ _ (fun _ _ => h)) fun _ => trivial

theorem oneMarkedNode {A : Type} (t : Bool → Script A)
    (h0 : Plain (t false)) (h1 : OneCut (t true)) : OneCut (node 1 t) := by
  intro mark total
  refine oneBeforePlain _ (fun xs : Tuple A total => done (⟨total,xs⟩ : Word A)) ?_ (fun _ => trivial)
  suffices aux : ∀ n i, OneCut (children (fun j => t (decide (j ∈ [mark]))) n i) from aux _ _
  intro n
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro i
    by_cases he : i = mark
    · subst i
      apply oneBeforePlain
      · simpa using h1
      · intro x
        apply plainBind
        · apply plainChildren
          intro j hj
          simpa [show j ≠ mark by omega] using h0
        · intro xs
          trivial
    · apply plainBeforeOne
      · simpa [he] using h0
      · intro x
        exact oneBeforePlain _ _ (ih _) fun _ => trivial


theorem oneCutWinsTriangle (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (win : (game.score (wins G true)).outcome f true) (p : Script Tree) (last : ℕ)
    (hp : OneCut p) (h : ((increasing (p.interleave tree) last).score (wins G true)).outcome f true) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  induction p generalizing last with
  | done x =>
    obtain ⟨_,hx⟩ := forceWitness _ _ _ (finishForce tree _ (wins G true) id f last h)
    exact (Bool.noConfusion hx.2 : False).elim
  | cut p => exact insideSingleCutTriangle G f win p hp last h
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ih _ _ (hp _) hn
  | builder t ih =>
    obtain ⟨k,hk⟩ := h.exists
    change ((if last < f k then increasing ((t (f k)).interleave tree) (f k)
      else LabelledGame.terminal none).score (wins G true)).outcome f true at hk
    split at hk
    · exact ih _ _ (hp _) hk
    · exact False.elim hk

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

def openingLayout (d : ℕ) : Bool → List HeaderReader
  | false => List.replicate (d+1) .first ++ List.replicate (d+1) .second
  | true => .both :: (List.replicate d .second ++ List.replicate d .first)

abbrev LeftWin (f : ℕ → ℕ) (G : SimpleGraph Tree) (b : Bool)
    (p : Script Tree) (last : ℕ) :=
  ((increasing (p.interleave tree) last).score (wins G b)).outcome f true

theorem leftWinStep (f : ℕ → ℕ) (G : SimpleGraph Tree) (b : Bool)
    (t : ℕ → Script Tree) (last : ℕ) (h : LeftWin f G b (.builder t) last) :
    ∀ᶠ i in atTop, LeftWin f G b (t (f i)) (f i) := by
  apply h.mono
  intro i hi
  change ((if last < f i then increasing ((t (f i)).interleave tree) (f i)
    else LabelledGame.terminal none).score (wins G b)).outcome f true at hi
  split at hi
  · exact hi
  · exact False.elim hi

theorem synchronizeOpeningRoots (f : ℕ → ℕ) (hf : StrictMono f)
    (G : SimpleGraph Tree) (d : ℕ) (b : Bool) (h : LeftWin f G b (node (d+1) block) 0) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = openingLayout d b ∧
      (0 :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      LeftWin f G b (nodeBody block (headerIndices false xs) total) total ∧
      LeftWin f G b (nodeBody block (headerIndices true xs) total) total := by
  have counts (c : Bool) : headerCount c (openingLayout d b) = d+1 := by
    cases b <;> cases c <;> simp [headerCount,openingLayout,HeaderReader.reads]
  apply synchronizeNodes _ hf _ _ _ _ _ (leftWinStep f G b) (leftWinStep f G b) 0 0
  · rwa [counts]
  · rwa [counts]

end Erdos591Proof.HeightTwoGame
