/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart10


namespace Erdos591Proof.HeightTwoGame
open Filter Script

def ArchitectStep {A : Type} (L : Script A → ℕ → Prop) : Prop :=
  ∀ t last, L (.architect t) last → ∃ n, L (t n) last

theorem chooseBlockCount {A : Type} (L : Script A → ℕ → Prop)
    (step : ArchitectStep L) (marked : Bool) (k : Word ℕ → Script A) (a : ℕ)
    (h : L ((block marked).bind k) a) :
    ∃ n, (0 < n ↔ marked = true) ∧ L ((node n leaf).bind k) a := by
  cases marked with
  | false => exact ⟨0,by simp,h⟩
  | true =>
    obtain ⟨n,hn⟩ := step _ _ h
    exact ⟨n+1,by simp,hn⟩

-- Both counts are chosen with the actual past in scope. Only after seeing
-- the counts do we select the order and overlap of the leaf marks.
theorem insideOtherSingleCut (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (win : (game.score (wins G true)).outcome f true)
    (mark n : ℕ) (assemble : Tuple (Word ℕ) (n+1) → Tree) (last : ℕ)
    (h : LeftWin f G true ((node 1 leaf).bind (remainingBlocks [mark] mark n assemble)) last) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  refine oneCutWinsTriangle G f win _ last ?_ h
  apply oneBeforePlain _ _ (oneMarkedNode leaf (fun _ => trivial) (fun _ => trivial))
  intro x
  apply plainBind
  swap
  · exact fun _ => trivial
  apply plainChildren
  intro j hj
  have hne : j ≠ mark := by omega
  change Plain (block (decide (j ∈ [mark])))
  simp only [List.mem_singleton,hne,decide_false]
  exact plainZeroNode leaf (fun _ => trivial)

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- This composite step advances through a whole unmarked gap and the
-- following leaf. The clock at that leaf dominates every move in the gap.
theorem playToNextLeaf {V B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (hL : BuilderStep f L) (hR : BuilderStep f R)
    (ms ts : List ℕ) (i len mark : ℕ) (lo : i ≤ mark) (hi : mark < i+len)
    (gap : ∀ j, i ≤ j → j < mark → j ∉ ms ∧ j ∉ ts)
    (assemble : Tuple ℕ len → V) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ)
    (hl : L (childRun (leafRun ms) len i assemble u) a)
    (hr : R (childRun (leafRun ts) len i assemble v) b) :
    ∃ (m : ℕ) (put : Tuple ℕ m → V) (last : ℕ),
      mark + m + 1 = i+len ∧ floor < last ∧
      L (cutIf (decide (mark ∈ ms)) (childRun (leafRun ms) m (mark+1) put u)) last ∧
      R (cutIf (decide (mark ∈ ts)) (childRun (leafRun ts) m (mark+1) put v)) last := by
  have plain (j : ℕ) (hj : i ≤ j) (he : j < mark) :
      Plain (leafRun ms j) ∧ leafRun ms j = leafRun ts j := by
    obtain ⟨hm,ht⟩ := gap j hj he
    simp [leafRun,hm,ht]
    exact fun _ => trivial
  obtain ⟨m,put,opt,hm,hs,hp,hq⟩ := playChildPrefix f hf L R hL hR _ _ len i mark
    lo hi.le plain assemble u v a b floor hl hr
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨x,hx,hp',hq'⟩ := playSharedLeaf f hf L R hL hR ms ts mark m put u v
      _ _ (opt.getD floor) hp hq
    refine ⟨m,(fun xs => put (toLex (x,xs))),x,by omega,?_,hp',hq'⟩
    cases opt with
    | none => exact hx
    | some z => exact (hs z rfl).trans hx

-- These two positions use a single convention for the player about to
-- move. A left cut changes to right play, and a right cut restores left play.
def PairTurn {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (left : Bool) (p : Script A) (q : Script B) (last : ℕ) : Prop :=
  ((increasing ((if left then p else .cut p).interleave q) last).score P).outcome f true

theorem clockBuilder {A : Type} (f : ℕ → ℕ) (P : Option A → Prop) (hb : ¬ P none)
    (t : ℕ → LabelledGame (Option A)) (a : ℕ)
    (h : ((increasing (.builder t) a).score P).outcome f true) :
    ∀ᶠ k in atTop, ((increasing (t (f k)) (f k)).score P).outcome f true := by
  apply h.mono
  intro i hi
  change ((if a < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score P).outcome f true at hi
  split at hi
  · exact hi
  · exact (hb hi).elim

theorem leftTurnBuilder {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (q : Script B) :
    BuilderStep f (fun p => PairTurn f P true p q) := by
  intro t a h
  exact clockBuilder f P hb (fun j => (t j).interleave q) a h

theorem rightTurnBuilder {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (p : Script A) :
    BuilderStep f (PairTurn f P false p) := by
  intro t a h
  exact clockBuilder f P hb (fun j => (cut p).interleave (t j)) a h

theorem leftTurnArchitect {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (q : Script B) : ArchitectStep (fun p => PairTurn f P true p q) :=
  fun _ _ h => h

theorem rightTurnArchitect {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (p : Script A) : ArchitectStep (PairTurn f P false p) :=
  fun _ _ h => h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- Tree 2 can open as soon as the left player of 12 has switched to it.
-- The root mark common to 12 and 23 is last for 12 and first for 23.
def outsideMiddleLayout (r d : ℕ) : List HeaderReader :=
  List.replicate r .first ++ [.both] ++ List.replicate d .second

theorem openOutsideMiddle (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Script Tree) (r d a b floor : ℕ)
    (h₁ : PairTurn f (wins G false) false p (node (r+1) block) a)
    (h₂ : LeftWin f G false (node (d+1) block) b) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = outsideMiddleLayout r d ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      PairTurn f (wins G false) false p (nodeBody block (headerIndices false xs) total) total ∧
      LeftWin f G false (nodeBody block (headerIndices true xs) total) total := by
  apply synchronizeNodes f hf _ block block _ _ (rightTurnBuilder f _ id p)
    (leftWinStep f G false) a b floor
  · simpa [headerCount,outsideMiddleLayout,HeaderReader.reads] using h₁
  · simpa [headerCount,outsideMiddleLayout,HeaderReader.reads,Nat.add_comm] using h₂

-- At Tree 3 both games are reading their right endpoint. The outside
-- layout puts all 13 blocks first; the inside layout shares the last 23
-- block with the first 13 block.
def thirdRootLayout (r t : ℕ) : Bool → List HeaderReader
  | false => List.replicate (r+1) .first ++ List.replicate (t+1) .second
  | true => List.replicate t .second ++ [.both] ++ List.replicate r .first

theorem openThirdRoot (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (inside : Bool) (p q : Script Tree) (r t a b floor : ℕ)
    (h₁ : PairTurn f (wins G inside) false p (node (r+1) block) a)
    (h₂ : PairTurn f (wins G inside) false q (node (t+1) block) b) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = thirdRootLayout r t inside ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      PairTurn f (wins G inside) false p (nodeBody block (headerIndices false xs) total) total ∧
      PairTurn f (wins G inside) false q (nodeBody block (headerIndices true xs) total) total := by
  apply synchronizeNodes f hf _ block block _ _ (rightTurnBuilder f _ id p)
    (rightTurnBuilder f _ id q) a b floor
  · cases inside <;> simpa [headerCount,thirdRootLayout,HeaderReader.reads,Nat.add_comm] using h₁
  · cases inside <;> simpa [headerCount,thirdRootLayout,HeaderReader.reads,Nat.add_comm] using h₂

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script Filter

-- Facts true of every increasing play can be stored in the winning
-- condition. They then survive every later choice of a common Builder value.
theorem strengthenClocked {A : Type} (f : ℕ → ℕ) (P Q : Option A → Prop)
    (hb : ¬ P none) (t : LabelledGame (Option A)) (a : ℕ)
    (all : ∀ x s, P (some x) → Follows t s (some x) →
      (a :: s.filterMap Event.number).Pairwise (· < ·) → Q (some x))
    (h : ((increasing t a).score P).outcome f true) :
    ((increasing t a).score Q).outcome f true := by
  induction t generalizing a with
  | terminal x =>
    cases x with
    | none => exact (hb h).elim
    | some x => exact all x [] h (.done _) (by simp)
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,ih n a (fun x s hx hs ho => all x (.architect n :: s) hx (.architect hs) ho) hn⟩
  | builder t ih =>
    apply h.mono
    intro i hi
    change ((if a < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score P).outcome f true at hi
    change ((if a < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score Q).outcome f true
    by_cases ha : a < f i
    · rw [if_pos ha] at hi ⊢
      apply ih _ _ _ hi
      intro x s hx hs ho
      apply all x (.builder (f i) :: s) hx (.builder hs)
      apply List.pairwise_cons.mpr
      refine ⟨?_,ho⟩
      intro j hj
      change j ∈ f i :: s.filterMap Event.number at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ha
      · exact ha.trans ((List.pairwise_cons.mp ho).1 _ hj)
    · rw [if_neg ha] at hi
      exact (hb hi).elim

def FitsPivot (k j s : ℕ) (ds : List ℕ) : Prop :=
  ∃ count pre e tail, ds = count :: (pre ++ e :: tail) ∧ j = pre.length ∧
    s = (pre.map (·+1)).sum ∧ j < count ∧ s ≤ k ∧ k < s+(e+1)

def pivotWins (G : SimpleGraph Tree) (k j s : ℕ) :
    Option ((List ℕ × Tree) × (List ℕ × Tree) × Bool) → Prop
  | none => False
  | some ((_,x),(ds,y),b) => G.Adj x y ∧ b = true ∧ FitsPivot k j s ds

theorem enforceInsidePivot (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (d mark n m k : ℕ) (rest : List (HeaderReader × ℕ))
    (assemble : Tuple (Word ℕ) (n+1) → Tree)
    (layout : ((HeaderReader.both,mark) :: rest).map Prod.fst = openingLayout d true)
    (ordered : (0 :: (mark :: (rest.map Prod.snd ++ [mark+n]))).Pairwise (· < ·))
    (hk : k+1 = m+1 - (if d=0 then 1 else 0))
    (pivot : Fin (k+1) × Fin (k+1)) (a : ℕ) :
    let p := (node (m+1) leaf).bind (remainingBlocks
      (headerIndices false ((HeaderReader.both,mark)::rest)) mark n assemble)
    PairTurn f (fun z => wins G true (forgetCounts z) ∧ opponentPivot k z = pivot)
      true (markCounts p []) (markCounts tree []) a →
    PairTurn f (pivotWins G k pivot.1.val pivot.2.val) true
      (markCounts p []) (markCounts tree []) a := by
  intro p h
  refine strengthenClocked f _ _ (fun h => h.1.elim) _ a ?_ h
  rintro ⟨⟨ns,x⟩,⟨ds,y⟩,b⟩ ev ⟨hw,hp⟩ he hs
  change G.Adj x y ∧ b = true at hw
  obtain ⟨hxy,rfl⟩ := hw
  obtain ⟨l,r,hl,hr,hw⟩ := readInterleave (markCounts p []) (markCounts tree []) he
  obtain ⟨count,pre,e,tail,hd,he,hj,hlo,hhi⟩ :=
    insidePivotInReply d mark n m k rest assemble layout ordered hk hl hr hw hs
  have hp' := congrArg (fun v : Fin (k+1) × Fin (k+1) => (v.1.val,v.2.val)) hp
  change ((cutPivot k ds.tail).1,(cutPivot k ds.tail).2) =
    (pivot.1.val,pivot.2.val) at hp'
  rw [he] at hp'
  obtain ⟨hp₁,hp₂⟩ := Prod.mk.inj hp'
  exact ⟨hxy,rfl,count,pre,e,tail,hd,hp₁.symm,hp₂.symm,hp₁ ▸ hj,hp₂ ▸ hlo,hp₂ ▸ hhi⟩

-- At the moment Tree 2 chooses its root count, the strengthened payoff
-- already implies that the pivot block is among those selected.
theorem pivotBeforeRootAllocation (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (k j s a count : ℕ) (p : Script (List ℕ × Tree))
    (h : PairTurn f (pivotWins G k j s) false p (markCounts (node count block) [count]) a) :
    j < count := by
  obtain ⟨_,⟨ds,y⟩,_,_,_,_,hw,_,hr,_,_⟩ := completePairPosition f _ (fun h => h)
    (cut p) (markCounts (node count block) [count]) a h
  rcases hw.2.2 with ⟨c,pre,e,tail,hd,_,_,hj,_,_⟩
  have hist := (readCountHistory _ [count] hr).2
  rw [hd] at hist
  exact (List.cons.inj hist).1 ▸ hj

def insideMiddleLayout (count d j : ℕ) : List HeaderReader :=
  List.replicate j .first ++ List.replicate d .second ++ [.both] ++
    List.replicate (count-(j+1)) .first

theorem openInsideMiddle (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (k j s a b floor d : ℕ) (opponent : Script Tree) (p : Script (List ℕ × Tree))
    (h₁ : PairTurn f (pivotWins G k j s) false p (markCounts tree []) a)
    (h₂ : PairTurn f (wins G true) true (node (d+1) block) opponent b) :
    ∃ count, j < count ∧ ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ),
      xs.map Prod.fst = insideMiddleLayout count d j ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      PairTurn f (pivotWins G k j s) false p
        (markCounts (nodeBody block (headerIndices false xs) total) [count]) total ∧
      PairTurn f (wins G true) true (nodeBody block (headerIndices true xs) total) opponent total := by
  obtain ⟨count,hc⟩ := h₁
  have hj := pivotBeforeRootAllocation G f k j s a count p hc
  refine ⟨count,hj,?_⟩
  let L (q : Script Tree) := PairTurn f (pivotWins G k j s) false p (markCounts q [count])
  have step : BuilderStep f L := fun t last h =>
    rightTurnBuilder f (pivotWins G k j s) id p (fun v => markCounts (t v) [count]) last h
  apply synchronizeNodes f hf _ block block L (fun t => PairTurn f (wins G true) true t opponent) step
    (leftTurnBuilder f _ id opponent) a b floor
  · have he : headerCount false (insideMiddleLayout count d j) = count := by
      simp [headerCount,insideMiddleLayout,HeaderReader.reads]
      omega
    rwa [he]
  · simpa [headerCount,insideMiddleLayout,HeaderReader.reads,Nat.add_comm] using h₂

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script Filter

theorem headerMemValues (b : Bool) (xs : List (HeaderReader × ℕ)) :
    ∀ j ∈ headerIndices b xs, j ∈ xs.map Prod.snd := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩

-- This is the first physical hand-off of both schedules. The same leaf
-- value updates both games, including the game whose reader skips the cut.
theorem firstLeafHandoff {B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (hL : BuilderStep f L) (hR : BuilderStep f R) (reader : HeaderReader)
    (hfirst : reader.reads false = true) (mark total a b floor : ℕ)
    (rest : List (HeaderReader × ℕ))
    (sorted : (0 :: mark :: (rest.map Prod.snd ++ [total])).Pairwise (· < ·))
    (u : Word ℕ → Script B) (v : Word ℕ → Script C) :
    let xs := (reader,mark)::rest
    L ((nodeBody leaf (headerIndices false xs) total).bind u) a →
    R ((nodeBody leaf (headerIndices true xs) total).bind v) b →
    ∃ (n last : ℕ) (put : Tuple ℕ n → Word ℕ), mark+n = total ∧ floor < last ∧
      L (.cut (childRun (leafRun (headerIndices false xs)) n (mark+1) put u)) last ∧
      R (cutIf (reader.reads true) (childRun (leafRun (headerIndices true xs)) n
        (mark+1) put v)) last := by
  intro xs hl hr
  simp only [nodeBody,bindAssocScript,Script.bind] at hl hr
  have lo := (List.pairwise_cons.mp sorted).1 mark List.mem_cons_self
  have lower := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1
  have hi := lower total (List.mem_append_right _ List.mem_cons_self)
  have gap (c : Bool) (j : ℕ) (hj : j < mark) : j ∉ headerIndices c xs := by
    intro mem
    have hv := headerMemValues c xs j mem
    rcases List.mem_cons.mp hv with e | hh
    · omega
    · exact hj.asymm (lower j (List.mem_append_left _ hh))
  obtain ⟨n,put,last,hn,hclock,hp,hq⟩ := playToNextLeaf f hf L R hL hR _ _ 1 total mark lo
    (by omega) (fun z _ hz => ⟨gap false z hz,gap true z hz⟩) _ u v a b floor hl hr
  have nr (c : Bool) : mark ∉ headerIndices c rest := fun h =>
    lt_irrefl mark (lower mark (List.mem_append_left _ (headerMemValues c rest mark h)))
  have test (c : Bool) : decide (mark ∈ headerIndices c xs) = reader.reads c := by
    cases e : reader.reads c with
    | false =>
      have he : headerIndices c xs = headerIndices c rest := by
        simp [xs,headerIndices,e]
      simp [he,nr c]
    | true =>
      have he : headerIndices c xs = mark :: headerIndices c rest := by
        simp [xs,headerIndices,e]
      simp [he]
  rw [test false,hfirst] at hp
  rw [test true] at hq
  exact ⟨n,last,put,by omega,hclock,hp,hq⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

theorem openOutsideMiddleFromCut (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Script Tree) (d a b floor : ℕ)
    (h₁ : PairTurn f (wins G false) false p tree a)
    (h₂ : LeftWin f G false (node (d+1) block) b) :
    ∃ (r : ℕ) (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = outsideMiddleLayout r d ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      PairTurn f (wins G false) false p (nodeBody block (headerIndices false xs) total) total ∧
      LeftWin f G false (nodeBody block (headerIndices true xs) total) total := by
  obtain ⟨r,hr⟩ := h₁
  cases r with
  | zero =>
    have h := noCutsRight p (node 0 block) (noCutsNode _ (noCutsNode leaf (fun _ => trivial)))
      (wins G false) id f a hr
    obtain ⟨_,hx⟩ := forceWitness _ _ _ h
    obtain ⟨_,hb⟩ := forceWitness _ _ _ hx
    exact Bool.noConfusion hb.2
  | succ r => exact ⟨r,openOutsideMiddle G f hf p r d a b floor hr h₂⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- A completed edge only imposes a one-tree restriction on its unfinished
-- endpoint. Transfer that restriction to the other decoration of the same
-- physical suffix, even if it still has many switches to make.
def Transfers {A : Type} (f : ℕ → ℕ) (p q : Script A) : Prop :=
  ∀ P, Force f P p → Keep f P q

theorem keepMono {A : Type} (f : ℕ → ℕ) (p : Script A) (P Q : A → Prop)
    (implies : ∀ x, P x → Q x) (h : Keep f P p) : Keep f Q p := by
  induction p with
  | done => exact implies _ h
  | cut p ih => exact ih h
  | architect t ih => exact fun i => ih i (h i)
  | builder t ih => exact h.mono fun i hi => ih _ hi

theorem Transfers.bind {A B : Type} {f : ℕ → ℕ} {p q : Script A}
    {k l : A → Script B} (hp : Transfers f p q) (hkl : ∀ x, Transfers f (k x) (l x)) :
    Transfers f (p.bind k) (q.bind l) := by
  intro P h
  apply (keepBind ..).mpr
  exact keepMono f q _ _ (fun x => hkl x P) (hp _ ((forceBind ..).mp h))

theorem Transfers.children {A : Type} {f : ℕ → ℕ} {p q : ℕ → Script A}
    (n i : ℕ) (h : ∀ j, i ≤ j → Transfers f (p j) (q j)) :
    Transfers f (children p n i) (children q n i) := by
  induction n generalizing i with
  | zero => exact fun _ h => h
  | succ n ih =>
    apply (h i le_rfl).bind
    intro x
    exact (ih (i+1) (fun j hj => h j (by omega))).bind fun _ _ h => h

theorem transfersBlocks (f : ℕ → ℕ) (ms ts : List ℕ) (i : ℕ) :
    Transfers f (blockAt ms i) (blockAt ts i) := by
  intro P h
  have k (b : Bool) (Q : ℕ → Prop) : Keep f Q (leaf b) ↔ leafQuantifier f Q := by
    cases b <;> rfl
  have s (b : Bool) (Q : ℕ → Prop) : Force f Q (leaf b) ↔ leafQuantifier f Q := by
    cases b <;> rfl
  cases e : decide (i ∈ ms) <;> cases e' : decide (i ∈ ts) <;>
    simpa [blockAt,e,e',block,Keep,nodeKeep f leaf _ k] using
      (show wordQuantifier f (leafQuantifier f) P by
        simpa [blockAt,e,block,Force,nodeForce f leaf _ s] using h)

theorem transfersChildRun {A V B : Type} (f : ℕ → ℕ) (p q : ℕ → Script A)
    (n i : ℕ) (assemble : Tuple A n → V) (k l : V → Script B)
    (hc : ∀ j, i ≤ j → Transfers f (p j) (q j)) (hk : ∀ x, Transfers f (k x) (l x)) :
    Transfers f (childRun p n i assemble k) (childRun q n i assemble l) :=
  (Transfers.children n i hc).bind fun _ => hk _

theorem winAndKeeps {A : Type} (f : ℕ → ℕ) (p : LabelledGame A) (P Q : A → Prop)
    (h : (p.score P).outcome f true) (hq : Keeps f Q p) :
    (p.score (fun x => P x ∧ Q x)).outcome f true := by
  induction p with
  | terminal => exact ⟨h,hq⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i hi (hq i)⟩
  | builder t ih => exact (h.and hq).mono fun _ hi => ih _ hi.1 hi.2

theorem retainEndpointRestrictions {A B : Type} (f : ℕ → ℕ) (p : Script A) (q : Script B)
    (left : Bool) (a : ℕ) (P : Option (A × B × Bool) → Prop) (U : A → Prop) (V : B → Prop)
    (hp : Keep f U p) (hq : Keep f V q) (win : PairTurn f P left p q a) :
    PairTurn f (fun z => P z ∧ pairProperty U V z) left p q a := by
  apply winAndKeeps _ _ _ _ win
  apply keepsIncreasing _ _ trivial
  apply keepsInterleave _ _ _ _ q _ hq
  cases left <;> exact hp

-- Once one vertex x is fixed, finish the remaining game with both
-- endpoint restrictions. The remaining game may be on either player's turn.
theorem closeRemainingPair (G : SimpleGraph Tree) (f : ℕ → ℕ) (x : Tree)
    (p q : Script Tree) (active inside : Bool) (last : ℕ)
    (hp : Keep f (G.Adj x) p) (hq : Keep f (G.Adj x) q)
    (h : PairTurn f (wins G inside) active p q last) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  have hw := retainEndpointRestrictions f p q active last _ _ _ hp hq h
  obtain ⟨⟨y,z,b⟩,_,hs,_,_⟩ := clockedWitness f _ (fun h => h.1.elim)
    ((if active then p else cut p).interleave q) last hw
  exact ⟨y,z,hs.2.1,hs.2.2,hs.1.1⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- After fixing the pivot, the strengthened payoff must be kept during the
-- first block allocation. This version takes any payoff on the two recorded
-- scripts, including the one that enforces the pivot inequalities.
theorem insideFirstLeaf (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option ((List ℕ × Tree) × (List ℕ × Tree) × Bool) → Prop) (hb : ¬ P none)
    (s k m r a b floor : ℕ) (hs : s ≤ k) (hk : k ≤ m)
    (u v : Word ℕ → Script Tree)
    (hl : PairTurn f P true (markCounts ((node (m+1) leaf).bind u) []) (markCounts tree []) a)
    (hr : LeftWin f G true ((node (r+1) leaf).bind v) b) :
    ∃ (marks : List (HeaderReader × ℕ)) (idx n last : ℕ) (put : Tuple ℕ n → Word ℕ),
      marks.map Prod.fst = insideLeafLayout s (k+1) m r ∧ (marks.map Prod.snd).head? = some idx ∧
      (0 :: (marks.map Prod.snd ++ [idx+n])).Pairwise (· < ·) ∧ idx+n < last ∧ floor < last ∧
      PairTurn f P false
        (markCounts (childRun (leafRun (headerIndices false marks)) n (idx+1) put u) [])
        (markCounts tree []) last ∧
      LeftWin f G true (cutIf (decide (s=0))
        (childRun (leafRun (headerIndices true marks)) n (idx+1) put v)) last := by
  let L (p : Script Tree) := PairTurn f P true (markCounts p []) (markCounts tree [])
  have step : BuilderStep f L := fun t a h =>
    leftTurnBuilder f P hb (markCounts tree []) (fun j => markCounts (t j) []) a h
  let plan := insideLeafLayout s (k+1) m r
  have cm : headerCount false plan = m+1 := by
    simp [plan,headerCount,insideLeafLayout,HeaderReader.reads]
    omega
  have cr : headerCount true plan = r+1 := by
    simp [plan,headerCount,insideLeafLayout,HeaderReader.reads]
  obtain ⟨xs,total,layout,sorted,hp,hq⟩ := synchronizeNodes f hf plan leaf leaf
    (fun p => L (p.bind u)) (fun p => LeftWin f G true (p.bind v))
    (fun t a h => step (fun j => (t j).bind u) a h)
    (fun t a h => leftWinStep f G true (fun j => (t j).bind v) a h) a b floor
    (cm ▸ hl) (cr ▸ hr)
  cases xs with
  | nil => cases s <;> simp [plan,insideLeafLayout,List.replicate_succ] at layout
  | cons x rest =>
    obtain ⟨rd,idx⟩ := x
    have read : rd.reads false = true ∧ rd.reads true = decide (s = 0) := by
      cases s with
      | zero =>
        have h : rd = .both := (List.cons.inj (by
          simpa only [plan,insideLeafLayout,List.replicate_zero,List.nil_append,List.cons_append,
            List.map_cons] using layout)).1
        subst rd
        decide
      | succ s =>
        have h : rd = .first := (List.cons.inj (by
          simpa only [plan,insideLeafLayout,List.replicate_succ,List.cons_append,List.map_cons] using layout)).1
        subst rd
        exact ⟨rfl,rfl⟩
    have sorted' : (0 :: idx :: (rest.map Prod.snd ++ [total])).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun j hj => (Nat.zero_le floor).trans_lt
        ((List.pairwise_cons.mp sorted).1 j hj),(List.pairwise_cons.mp sorted).2⟩
    obtain ⟨n,last,put,hn,ht,hL,hR⟩ := firstLeafHandoff f hf L (LeftWin f G true)
      step (leftWinStep f G true) rd read.1 idx total total total total rest sorted' u v hp hq
    rw [read.2] at hR
    exact ⟨_,idx,n,last,put,layout,rfl,by simpa only [hn,List.map_cons,List.cons_append] using sorted',by simpa only [hn] using ht,((List.pairwise_cons.mp sorted).1 total
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).trans ht,hL,hR⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

structure InsideHandoff (G : SimpleGraph Tree) (f : ℕ → ℕ) (d : ℕ) where
  mark : ℕ
  rest : List (HeaderReader × ℕ)
  n : ℕ
  put : Tuple (Word ℕ) (n+1) → Tree
  m : ℕ
  r : ℕ
  k : ℕ
  j : ℕ
  s : ℕ
  rootOrder : ((HeaderReader.both,mark)::rest).map Prod.fst = openingLayout d true
  rootClock : (0 :: mark :: (rest.map Prod.snd ++ [mark+n])).Pairwise (· < ·)
  threshold : k+1 = m+1 - (if d=0 then 1 else 0)
  offsetBound : s ≤ k
  secondMulti : d ≠ 0 ∨ r ≠ 0
  leaves : List (HeaderReader × ℕ)
  leafOrder : leaves.map Prod.fst = insideLeafLayout s (k+1) m r
  idx : ℕ
  len : ℕ
  last : ℕ
  firstLeafIndex : (leaves.map Prod.snd).head? = some idx
  leafClock : (0 :: (leaves.map Prod.snd ++ [idx+len])).Pairwise (· < ·)
  afterLeaf : idx+len < last
  pack : Tuple ℕ len → Word ℕ
  count : ℕ
  pivotBound : j < count
  middle : List (HeaderReader × ℕ)
  size : ℕ
  middleOrder : middle.map Prod.fst = insideMiddleLayout count d j
  middleClock : (last :: (middle.map Prod.snd ++ [size])).Pairwise (· < ·)
  game12 : PairTurn f (pivotWins G k j s) false
    (markCounts (childRun (leafRun (headerIndices false leaves)) len (idx+1) pack
      (remainingBlocks (headerIndices false ((HeaderReader.both,mark)::rest)) mark n put)) [])
    (markCounts (nodeBody block (headerIndices false middle) size) [count]) size
  game13 : LeftWin f G true (cutIf (decide (s=0))
    (childRun (leafRun (headerIndices true leaves)) len (idx+1) pack
      (remainingBlocks (headerIndices true ((HeaderReader.both,mark)::rest)) mark n put))) last
  game23 : PairTurn f (wins G true) true (nodeBody block (headerIndices true middle) size) positiveTree size

theorem insideFirstHandoff (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (d : ℕ) (h : LeftWin f G true (node (d+1) block) 0) :
    (∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨
      ∃ g : ℕ → ℕ, StrictMono g ∧ Nonempty (InsideHandoff G (f ∘ g) d) := by
  obtain tri | ⟨mark,rest,total,n,put,m,r,a,b,k,g,pivot,ord,sorted,hn,hk,hg,hp,hq,h₂⟩ :=
    prepareInsideOpening G f hf d h
  · exact Or.inl tri
  subst total
  by_cases multi : d ≠ 0 ∨ r ≠ 0
  · obtain tri | hpos := positiveReplyOrTriangle G (f ∘ g) (d+1) true h₂
    · exact Or.inl tri
    right
    have pred := enforceInsidePivot G (f ∘ g) d mark n m k rest put ord sorted hk pivot a hp
    have km : k ≤ m := by split at hk <;> omega
    obtain ⟨leaves,idx,len,last,pack,hlo,hfirst,hleaf,hafter,_,h₁,h₃⟩ := insideFirstLeaf G (f ∘ g) (hf.comp hg)
      (pivotWins G k pivot.1.val pivot.2.val) id pivot.2.val k m r a b (max a b)
      (by have := pivot.2.isLt; omega) km _ _ pred hq
    obtain ⟨count,hcount,middle,size,hmo,hmclock,h₄,h₅⟩ :=
      openInsideMiddle G (f ∘ g) (hf.comp hg) _ _ _ last 0 last d positiveTree _ h₁ hpos
    exact ⟨g,hg,⟨⟨mark,rest,n,put,m,r,k,pivot.1.val,pivot.2.val,ord,sorted,hk,by have := pivot.2.isLt; omega,multi,
      leaves,hlo,idx,len,last,hfirst,hleaf,hafter,pack,count,hcount,middle,size,hmo,hmclock,h₄,h₃,h₅⟩⟩⟩
  · left
    push Not at multi
    obtain ⟨rfl,rfl⟩ := multi
    have empty : rest = [] := by simpa [openingLayout] using (List.cons.inj ord).2
    subst rest
    exact insideOtherSingleCut G (f ∘ g) ⟨1,h₂⟩ mark n put b hq

end Erdos591Proof.HeightTwoGame
