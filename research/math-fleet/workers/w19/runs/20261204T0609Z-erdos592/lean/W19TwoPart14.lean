/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart13


namespace Erdos591Proof.HeightTwoGame
open Script

theorem outsideFirstReturn (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (d : ℕ) (x : Exclusive false (List.replicate d .second)) (y : Script Tree) (hm : Mandatory y)
    (a b floor : ℕ) (hl : PairTurn f (wins G false) true (x.run false) y a)
    (hr : LeftWin f G false (x.run true) b) :
    ∃ (v : Exclusive false (List.replicate d .second)) (last : ℕ), floor < last ∧
      PairTurn f (wins G false) false (v.run false) y last ∧ LeftWin f G false (v.run true) last := by
  let L (p : Script Tree) := PairTurn f (wins G false) true p y
  obtain stop | more := x.advance f hf L (LeftWin f G false) (leftTurnBuilder f _ id y)
    (leftWinStep f G false) (leftTurnArchitect f _ y) a b floor hl hr
  · obtain ⟨root,aa,_,h₁,_⟩ := stop
    have plain := root.plain false block (plainZeroNode leaf (fun _ => trivial)) done (fun _ => trivial)
      (by simp [headerCount,HeaderReader.reads])
    exact (outsideNeedsReturn G f _ y aa plain hm h₁).elim
  · obtain ⟨v,last,_,hs,hL,hR⟩ := more
    exact ⟨v,last,hs,hL,hR⟩

theorem middleMustSwitch (d : ℕ) (y : Exclusive false (.both :: List.replicate d .second)) :
    Mandatory (y.run false) := by
  have rootHit {V : Type} (n : ℕ)
      (root : NodeCursor (Word ℕ) V (List.replicate n (soleReader false) ++ .both :: List.replicate d .second))
      (k : V → Script Tree) : Mandatory (root.run false block k) :=
    root.mandatory false block k (by simp [headerCount,soleReader,HeaderReader.reads])
      (fun ms j hm n i lo hi _ _ h hs => laterBlockCut ms j hm n i lo hi h hs)
  cases y with
  | atRoot n root => exact fun _ _ h hs => rootHit n root done h hs
  | inBlock n m root inner =>
    apply mandatoryAfter
    exact fun ys _ _ h hs => rootHit n root (fun g => done (g (inner.put ys))) h hs

theorem outsidePivotLeaves (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (d t : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate d .second))
    (r n : ℕ) (leafs : NodeCursor ℕ (Word ℕ) (List.replicate n .first ++ .both :: List.replicate r .second))
    (x : Exclusive false (List.replicate t .second)) (a b c : ℕ)
    (h₁ : PairTurn f (wins G false) false (x.run false)
      (leafs.run false leaf (fun w => root.run false block (fun g => done (g w)))) a)
    (h₂ : LeftWin f G false (x.run true) b)
    (h₃ : LeftWin f G false (leafs.run true leaf (fun w => root.run true block (fun g => done (g w)))) c) :
    HasTriangle G := by
  let ky (side : Bool) (w : Word ℕ) := root.run side block fun g => done (g w)
  let R := LeftWin f G false
  induction n generalizing x a b c with
  | zero =>
    obtain ⟨tail,last,_,hl,hr⟩ := leafs.playLeaf f hf (PairTurn f (wins G false) false (x.run false))
      R (rightTurnBuilder f _ id _) (leftWinStep f G false) (ky false) (ky true) a c (max a (max b c)) h₁ h₃
    have emp : ∀ k, headerCount false (List.replicate k .second) = 0 := by
      intro k; simp [headerCount,HeaderReader.reads]
    have plain := tail.plain false leaf (fun _ => trivial) (ky false)
      (fun _ => root.plain false block (plainZeroNode leaf (fun _ => trivial)) _
        (fun _ => trivial) (emp d)) (emp r)
    have transfer := tail.transferRun f false true leaf (transfersLeafTags f) (ky false) (ky true)
      (fun _ => root.transferRun f false true block (transfersBlockTags f) _ _ (fun _ _ h => h))
    exact fromOutsideSharedCut G f hf _ _ _ _ last b last plain (x.transfer f false true) transfer hl h₂ hr
  | succ n ih =>
    obtain ⟨tail,last,_,hl,hr⟩ := leafs.soleLeaf false f hf (PairTurn f (wins G false) false (x.run false))
      R (rightTurnBuilder f _ id _) (leftWinStep f G false) (ky false) (ky true) a c (max a (max b c)) h₁ h₃
    have hit : Mandatory (tail.run false leaf (ky false)) := tail.mandatory false leaf (ky false) (by simp [headerCount,HeaderReader.reads])
      (fun ms j hj n i lo hi _ _ h hs => laterLeafCut ms j hj n i lo hi h hs)
    obtain ⟨v,next,_,h₁',h₂'⟩ := outsideFirstReturn G f hf t x _ hit last b last hl h₂
    exact ih tail v next next last h₁' h₂' hr

theorem outsidePivotBlock (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (d t : ℕ) (y : NodeCursor (Word ℕ) Tree (.both :: List.replicate d .second))
    (x : Exclusive false (List.replicate t .second)) (a b c : ℕ)
    (h₁ : PairTurn f (wins G false) false (x.run false) (y.run false block done) a)
    (h₂ : LeftWin f G false (x.run true) b) (h₃ : LeftWin f G false (y.run true block done) c) :
    HasTriangle G := by
  let L := PairTurn f (wins G false) false (x.run false)
  let R := LeftWin f G false
  have sl : BuilderStep f L := rightTurnBuilder f _ id _
  have sr : BuilderStep f R := leftWinStep f G false
  obtain ⟨root,opt,_,hl,hr⟩ := y.split block (plainZeroNode leaf (fun _ => trivial)) f hf L R sl sr
    done done a c (max a (max b c)) h₁ h₃
  let k (side : Bool) (w : Word ℕ) := root.run side block fun g => done (g w)
  obtain ⟨n,hn⟩ := hl
  obtain ⟨r,ht⟩ := hr
  have hn' : L ((node (n+1) leaf).bind (k false)) (opt.getD a) := hn
  have ht' : R ((node (r+1) leaf).bind (k true)) (opt.getD c) := ht
  let plan := List.replicate n HeaderReader.first ++ .both :: List.replicate r .second
  have cm : headerCount false plan = n+1 := by simp [plan,headerCount,HeaderReader.reads]
  have cr : headerCount true plan = r+1 := by simp [plan,headerCount,HeaderReader.reads]
  obtain ⟨marks,total,hm,sorted,hL,hR⟩ := synchronizeNodes f hf plan leaf leaf
    (fun s => L (s.bind (k false))) (fun s => R (s.bind (k true)))
    (fun q last h => sl (fun j => (q j).bind (k false)) last h)
    (fun q last h => sr (fun j => (q j).bind (k true)) last h)
    _ _ (max b (opt.getD (max a c))) (cm ▸ hn') (cr ▸ ht')
  let base : NodeCursor ℕ (Word ℕ) _ := NodeCursor.ofHeader marks total _ sorted
  let leafs := base.replan hm
  have run (side : Bool) : leafs.run side leaf (k side) =
      (nodeBody leaf (headerIndices side marks) total).bind (k side) :=
    NodeCursor.runOfHeader marks total _ sorted side leaf (k side)
  exact outsidePivotLeaves G f hf d t root r n leafs x total b total
    (by change L (leafs.run false leaf (k false)) total; rwa [run]) h₂
    (by change R (leafs.run true leaf (k true)) total; rwa [run])

theorem completeOutside12 (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (d t : ℕ) (y : Exclusive false (.both :: List.replicate d .second))
    (x : Exclusive false (List.replicate t .second)) (a b c : ℕ)
    (h₁ : PairTurn f (wins G false) false (x.run false) (y.run false) a)
    (h₂ : LeftWin f G false (x.run true) b) (h₃ : LeftWin f G false (y.run true) c) : HasTriangle G := by
  let L := PairTurn f (wins G false) false (x.run false)
  let R := LeftWin f G false
  obtain stop | more := y.advance f hf L R (rightTurnBuilder f _ id _) (leftWinStep f G false)
    (rightTurnArchitect f _ _) a c (max a (max b c)) h₁ h₃
  · obtain ⟨root,aa,cc,hl,hr⟩ := stop
    exact outsidePivotBlock G f hf d t root x aa b cc hl h₂ hr
  · obtain ⟨next,last,dec,_,hl,hr⟩ := more
    obtain ⟨v,z,_,hL,hR⟩ := outsideFirstReturn G f hf t x _ (middleMustSwitch d next) last b last hl h₂
    exact completeOutside12 G f hf d t next v z z last hL hR hr
termination_by y.rank
decreasing_by exact dec

theorem outsideTriangle (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (h : LeftWin f G false (node (d+1) block) 0) : HasTriangle G := by
  obtain ⟨xs,size,horder,hclock,hL,hR⟩ := synchronizeOpeningRoots f hf G d false h
  let base : NodeCursor (Word ℕ) Tree _ := NodeCursor.ofHeader xs size 0 hclock
  let first : NodeCursor (Word ℕ) Tree (soleReader false :: (List.replicate d .first ++ List.replicate (d+1) .second)) :=
    base.replan (horder.trans (by rw [openingLayout,List.replicate_succ]; rfl))
  have run (b : Bool) : first.run b block done = nodeBody block (headerIndices b xs) size := by
    change base.run b block done = _
    rw [show base = _ from rfl,NodeCursor.runOfHeader,bindDone]
  obtain ⟨m,root,leafs,last,_,hp,hq⟩ := first.firstSolo false f hf (LeftWin f G false)
    (LeftWin f G false) (leftWinStep f G false) (leftWinStep f G false) (fun _ _ h => h)
    size size size (by rwa [run]) (by rwa [run])
  let x : Exclusive false (List.replicate (d+1) .second) := .inBlock d m root leafs
  obtain ⟨r,ys,total,ho,hs,h₁,h₂⟩ := openOutsideMiddleFromCut G f hf (x.run false) d last 0 last hp h
  let mid : NodeCursor (Word ℕ) Tree _ := NodeCursor.ofHeader ys total last hs
  let y : Exclusive false (.both :: List.replicate d .second) := .atRoot r (mid.replan
    (by simpa [outsideMiddleLayout,List.append_assoc,soleReader] using ho))
  have midRun (b : Bool) : y.run b = nodeBody block (headerIndices b ys) total := by
    change mid.run b block done = _
    rw [show mid = _ from rfl,NodeCursor.runOfHeader,bindDone]
  exact completeOutside12 G f hf d (d+1) y x total last total (by rwa [midRun]) hq (by rwa [midRun])

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem walkRight {P : Option (Tree × Tree × Bool) → Prop} (f : ℕ → ℕ) (hb : ¬ P none)
    (p : Script Tree) (A : Prop)
    (doneCase : ∀ z a, PairTurn f P false p (done z) a → A)
    (cutCase : ∀ q a, PairTurn f P true p q a → A) (q : Script Tree) (a : ℕ)
    (h : PairTurn f P false p q a) : A := by
  induction q generalizing a with
  | done z => exact doneCase z a h
  | cut q => exact cutCase q a h
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ih n _ hn
  | builder t ih =>
    obtain ⟨n,hn⟩ := (rightTurnBuilder f P hb p t a h).exists
    exact ih _ _ hn

theorem insideRightDone (G : SimpleGraph Tree) (f : ℕ → ℕ) (z : Tree)
    (y x y' x' : Script Tree) (a b : ℕ) (hy : Transfers f y y') (hx : Transfers f x x')
    (h : PairTurn f (insidePromise G f y) false x (done z) a)
    (h' : PairTurn f (wins G true) true x' y' b) : HasTriangle G := by
  have hz := finishForce x (fun w => some (w,z,true)) (insidePromise G f y) (fun h => h.1.elim) f a h
  obtain ⟨_,hw⟩ := forceWitness _ _ _ hz
  have hX := hx _ (forcesMono f x _ _ (fun _ h => h.1.1.symm) hz)
  have hY := hy _ (forcesMono f y _ _ (fun _ h => h.symm) hw.2.2)
  exact ⟨z,closeRemainingPair G f z x' y' true true b hX hY h'⟩

theorem insideWithoutLeftCuts (G : SimpleGraph Tree) (f : ℕ → ℕ) (y x z : Script Tree) (a : ℕ)
    (hx : Plain x) (h : PairTurn f (insidePromise G f y) true x z a) : False := by
  have hp := noCutsFirst x z (plainNoCuts _ hx) (insidePromise G f y) (fun h => h.1.elim) f a h
  obtain ⟨_,hz⟩ := forceWitness _ _ _ hp
  obtain ⟨_,hw⟩ := forceWitness _ _ _ hz
  exact Bool.noConfusion hw.1.2

theorem completeInside13 (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (y y' : Script Tree) (hy : Transfers f y y') (t : ℕ) (x : Exclusive true (List.replicate t .first))
    (z : Script Tree) (a b : ℕ)
    (h₁ : PairTurn f (insidePromise G f y) true (x.run true) z a)
    (h₂ : PairTurn f (wins G true) true (x.run false) y' b) : HasTriangle G := by
  let P := insidePromise G f y
  let L (p : Script Tree) := PairTurn f P true p z
  let R (p : Script Tree) := PairTurn f (wins G true) true p y'
  obtain stop | more := x.advance f hf L R (leftTurnBuilder f P (fun h => h.1.elim) z)
    (leftTurnBuilder f _ id _) (leftTurnArchitect f P z) a b (max a b) h₁ h₂
  · obtain ⟨root,aa,_,hl,_⟩ := stop
    have plain := root.plain true block (plainZeroNode leaf (fun _ => trivial)) done
      (fun _ => trivial) (by simp [headerCount,HeaderReader.reads])
    exact (insideWithoutLeftCuts G f y _ z aa plain hl).elim
  · obtain ⟨next,last,dec,_,hl,hr⟩ := more
    apply walkRight f (P := P) (fun h => h.1.elim) (next.run true) _ _ _ z last hl
    · intro w aa hw
      exact insideRightDone G f w y _ y' _ aa last hy (next.transfer f true false) hw hr
    · intro q aa hq
      exact completeInside13 G f hf y y' hy t next q aa last hq hr
termination_by x.rank
decreasing_by exact dec

theorem insideFinalLeaves (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (y y' : Script Tree) (hy : Transfers f y y') (n m : ℕ) (x : NodeCursor ℕ (Word ℕ)
      (List.replicate n .second ++ List.replicate m .first))
    (u v : Word ℕ → Script Tree) (share : ∀ w, Transfers f (v w) (u w))
    (plain : ∀ w, Plain (v w)) (z : Script Tree) (a b : ℕ)
    (h₁ : PairTurn f (insidePromise G f y) true (x.run true leaf v) z a)
    (h₂ : PairTurn f (wins G true) true (x.run false leaf u) y' b) : HasTriangle G := by
  let P := insidePromise G f y
  induction n generalizing z a b with
  | zero =>
    have hpl := x.plain true leaf (fun _ => trivial) v plain (by simp [headerCount,HeaderReader.reads])
    exact (insideWithoutLeftCuts G f y _ _ a hpl h₁).elim
  | succ n ih =>
    obtain ⟨tail,last,_,hl,hr⟩ := x.soleLeaf true f hf (fun p => PairTurn f P true p z)
      (fun p => PairTurn f (wins G true) true p y') (leftTurnBuilder f P (fun h => h.1.elim) z)
      (leftTurnBuilder f _ id y') v u a b (max a b) h₁ h₂
    apply walkRight f (P := P) (fun h => h.1.elim) _ _ _ _ z last hl
    · intro w aa hw
      exact insideRightDone G f w y _ y' _ aa last hy
        (tail.transferRun f true false leaf (transfersLeafTags f) v u share) hw hr
    · intro q aa hw
      exact ih tail q aa last hw hr

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def InsideHandoff.rootTail {G f d} (h : InsideHandoff G f d) :
    NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate d .second ++ List.replicate d .first) where
  start := h.mark+1
  len := h.n
  put := fun ys w => h.put (toLex (w,ys))
  marks := h.rest
  roles := (List.cons.inj h.rootOrder).2
  lower := fun j hj => (List.pairwise_cons.mp (List.pairwise_cons.mp h.rootClock).2).1 j
    (List.mem_append_left _ hj)
  ordered := by
    obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h.rootClock).2).2
    apply List.pairwise_append.mpr
    refine ⟨ord,by simp,?_⟩
    intro j hj z hz
    obtain rfl := List.mem_singleton.mp hz
    have := lt j hj (h.mark+h.n) List.mem_cons_self
    omega

theorem InsideHandoff.rootTailRun {G f d} (h : InsideHandoff G f d) (b : Bool) (w : Word ℕ) :
    h.rootTail.run b block (fun g => done (g w)) = h.resumeFirst b w := by
  unfold NodeCursor.run childRun InsideHandoff.resumeFirst remainingBlocks
  apply congrArg (fun p : Script (Tuple (Word ℕ) h.n) => p.bind (fun ys => done (h.put (toLex (w,ys)))))
  apply childrenCongrFrom
  intro j hj
  change h.mark+1 ≤ j at hj
  simp only [InsideHandoff.rootTail,blockAt,headerTailMem HeaderReader.both h.mark j h.rest b (by omega)]
  rfl

-- From the last 23 switch of Tree 3, finish the diversion through the
-- middle pivot and then the whole inside schedule, including both possible
-- placements of Tree 1's final 12 mark.
theorem finishInsidePivot {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : NodeCursor ℕ (Word ℕ) (afterInsideShared h.k h.s h.m h.r))
    (q t : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate q .first))
    (inner : NodeCursor ℕ (Word ℕ) (List.replicate (h.k-h.s) .first ++ .both :: List.replicate t .first))
    (z z' : Script Tree) (plain : Plain z') (share : Transfers f z' z) (a b c : ℕ)
    (h₁ : PairTurn f (wins G true) false (x.run false leaf (h.resumeFirst false))
      (inner.run false leaf (fun w => root.run false block fun g => done (g w))) a)
    (h₂ : PairTurn f (wins G true) true (x.run true leaf (h.resumeFirst true)) z b)
    (h₃ : PairTurn f (wins G true) true
      (inner.run true leaf (fun w => root.run true block fun g => done (g w))) z' c) : HasTriangle G := by
  let ky (side : Bool) (w : Word ℕ) := root.run side block fun g => done (g w)
  let tail := List.replicate h.r HeaderReader.second ++ List.replicate (h.m-h.k) .first
  let xx := x.replan (show afterInsideShared h.k h.s h.m h.r = List.replicate (h.k-h.s) .first ++ tail by
    simp [afterInsideShared,tail,List.append_assoc])
  obtain ⟨v,w,b',last,_,h₄,h₅,h₆⟩ := handoffInsidePivot G f hf (h.k-h.s) tail (List.replicate t .first)
    xx inner (h.resumeFirst false) (h.resumeFirst true) (ky false) (ky true) z z' a b c
    (max a (max b c)) h₁ h₂ h₃
  let y (side : Bool) := w.run side leaf (ky side)
  have hy : Transfers f (y true) (y false) := w.transferRun f true false leaf (transfersLeafTags f) _ _
    (fun _ => root.transferRun f true false block (transfersBlockTags f) _ _ (fun _ _ h => h))
  have hp := absorbInside23 G f (y true) z' (v.run true leaf (h.resumeFirst true)) z true last b'
    (plainNoCuts _ plain) share h₆ h₅
  by_cases hd : d=0
  · apply insideFinalLeaves G f hf (y true) (y false) hy h.r (h.m-h.k) v (h.resumeFirst false)
      (h.resumeFirst true) _ _ z b' last hp h₄
    · intro u
      rw [← h.rootTailRun true u,← h.rootTailRun false u]
      exact h.rootTail.transferRun f true false block (transfersBlockTags f) _ _ (fun _ _ hx => hx)
    · intro u
      rw [← h.rootTailRun true u]
      apply h.rootTail.plain true block (plainZeroNode leaf (fun _ => trivial)) (fun g => done (g u)) (fun _ => trivial)
      simp [hd,headerCount]
  · have ht := h.threshold
    rw [if_neg hd,Nat.sub_zero] at ht
    have hk : h.m-h.k=0 := by omega
    let cur := v.replan (show tail = List.replicate h.r (soleReader true) by simp [tail,hk,soleReader])
    let vertex : Exclusive true (List.replicate d .first) := .inBlock d h.r h.rootTail cur
    have run (b : Bool) : vertex.run b = v.run b leaf (h.resumeFirst b) := by
      change v.run b leaf (fun w => h.rootTail.run b block (fun g => done (g w))) = _
      simp only [h.rootTailRun]
    exact completeInside13 G f hf (y true) (y false) hy d vertex z b' last (by rwa [run]) (by rwa [run])

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem zeroSorted {a : ℕ} {s : List Event} (h : (a :: s.filterMap Event.number).Pairwise (· < ·)) :
    (0 :: s.filterMap Event.number).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun j hj => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp h).1 j hj),(List.pairwise_cons.mp h).2⟩

theorem positiveTreeMandatory : Mandatory positiveTree := by
  intro s x h hs
  cases h with
  | @architect _ m u _ hu =>
    have hr : Reads tree (.architect (m+1)::u) x := .architect hu
    obtain ⟨ds,hd,he⟩ := treeControlShape hr hs
    have ha (v : ℕ) : control (.architect v) = true := rfl
    simp only [List.filter_cons,ha,if_true] at he
    have len := Event.architect.inj (List.cons.inj he).1
    have cnt := (shapeNumbers u).2
    rw [(List.cons.inj he).2,(shapeGroups ds).2] at cnt
    cases ds with
    | nil => simp at len
    | cons n ns =>
      have hh := hd n List.mem_cons_self
      simp only [List.sum_cons] at cnt
      simp only [List.count_cons]
      omega

theorem oneMarkedChildren (j n i : ℕ) : OneCut (children (leafRun [j]) n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    by_cases he : i=j
    · subst i
      apply oneBeforePlain
      · simp [leafRun,leaf,OneCut,Plain]
      · intro x
        apply plainBind
        · apply plainChildren
          intro l hl
          have ne : l ≠ j := by omega
          simp [leafRun,ne,leaf,Plain]
        · exact fun _ => trivial
    · apply plainBeforeOne
      · simp [leafRun,he,leaf,Plain]
      · exact fun _ => oneBeforePlain _ _ (ih _) (fun _ => trivial)

theorem NodeCursor.oneLeaf {V B : Type} {rs : List HeaderReader} (c : NodeCursor ℕ V rs)
    (b : Bool) (k : V → Script B) (hk : ∀ v, Plain (k v)) (num : headerCount b rs = 1) :
    OneCut (c.run b leaf k) := by
  have len := headerIndicesLength b c.marks
  rw [c.roles,num] at len
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp len
  apply oneBeforePlain
  · change OneCut (children (leafRun (headerIndices b c.marks)) c.len c.start)
    rw [hj]
    exact oneMarkedChildren _ _ _
  · exact fun _ => hk _

theorem oneRead {A : Type} (p : Script A) (hp : OneCut p) {s x}
    (h : Reads p s x) : s.count .cut ≤ 1 := by
  induction h with
  | done => simp
  | cut h ih => simp [noCutsRead _ (plainNoCuts _ hp) h]
  | builder h ih | architect h ih => simpa using ih (hp _)

theorem insideNeedsTwo (G : SimpleGraph Tree) (f : ℕ → ℕ) (p q : Script Tree)
    (a : ℕ) (one : OneCut p) (need : Mandatory q) (h : PairTurn f (wins G true) true p q a) : False := by
  obtain ⟨_,_,_,l,r,s,hw,hl,hr,weave,hs⟩ := completePairPosition f _ id p q a h
  obtain ⟨_,rfl⟩ := hw
  have bal := weave.cutBalance
  have lc := oneRead p one hl
  have rc := need hr ((zeroSorted hs).sublist (weave.localNumbers.2.cons_cons 0))
  change l.count .cut + 0 = r.count .cut + 1 at bal
  omega

theorem insideNeedsLast (G : SimpleGraph Tree) (f : ℕ → ℕ) (p q : Script Tree)
    (a : ℕ) (need : Mandatory p) (plain : Plain q) (h : PairTurn f (wins G true) false p q a) : False := by
  obtain ⟨_,_,_,_,r,s,hw,hl,hr,weave,hs⟩ := completePairPosition f _ id (cut p) q a h
  obtain ⟨_,rfl⟩ := hw
  cases hl with
  | @cut _ l _ hp =>
    have lc := need hp ((zeroSorted hs).sublist (weave.localNumbers.1.cons_cons 0))
    have rc := noCutsRead _ (plainNoCuts _ plain) hr
    have bal := weave.cutBalance
    change (Event.cut :: l).count .cut + 0 = r.count .cut + 1 at bal
    simp at bal
    omega

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

abbrev pivotRemainder (k s e : ℕ) :=
  List.replicate (k-s) HeaderReader.first ++ .both :: List.replicate (e-(k-s)) .first

inductive MiddleProgress (k s t : ℕ) where
  | earlier (y : Exclusive true (.both :: List.replicate t .first))
  | pivot (e n : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate t .first))
      (inner : NodeCursor ℕ (Word ℕ) (List.replicate n .second ++ pivotRemainder k s e))

def MiddleProgress.run {k s t} : MiddleProgress k s t → Bool → Script Tree
  | .earlier y,b => y.run b
  | .pivot _ _ root inner,b => inner.run b leaf (fun w => root.run b block (fun g => done (g w)))

def MiddleProgress.history {k s t} : MiddleProgress k s t → ℕ → List ℕ → List ℕ
  | .earlier _, count, pre => count::pre
  | .pivot e _ _ _, count, pre => count::(pre++[e])

theorem mandatoryExclusiveBoth (b : Bool) (tail : List HeaderReader) (y : Exclusive b (.both::tail)) :
    Mandatory (y.run b) := by
  have rootHit {V : Type} (n : ℕ) (root : NodeCursor (Word ℕ) V (List.replicate n (soleReader b) ++ .both::tail))
      (k : V → Script Tree) : Mandatory (root.run b block k) :=
    root.mandatory b block k (by cases b <;> simp [headerCount,soleReader,HeaderReader.reads])
      (fun ms j hm n i lo hi _ _ h hs => laterBlockCut ms j hm n i lo hi h hs)
  cases y with
  | atRoot n root => exact fun _ _ h hs => rootHit n root done h hs
  | inBlock n m root inner =>
    apply mandatoryAfter
    exact fun ys _ _ h hs => rootHit n root (fun g => done (g (inner.put ys))) h hs

theorem MiddleProgress.pending {k s t} (y : MiddleProgress k s t) : Mandatory (y.run true) := by
  cases y with
  | earlier y => exact fun h hs => mandatoryExclusiveBoth true _ y h hs
  | pivot e n root inner =>
    apply inner.mandatory true leaf _
    · simp [headerCount,pivotRemainder,HeaderReader.reads]
    · exact fun ms j hm n i lo hi _ _ h hs => laterLeafCut ms j hm n i lo hi h hs

theorem readyOneCut (k s t e : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate t .first))
    (inner : NodeCursor ℕ (Word ℕ) (pivotRemainder k s e)) :
    OneCut (inner.run true leaf (fun w => root.run true block (fun g => done (g w)))) := by
  apply inner.oneLeaf
  · exact fun _ => root.plain true block (plainZeroNode leaf (fun _ => trivial)) _ (fun _ => trivial)
      (by simp [headerCount,HeaderReader.reads])
  · simp [pivotRemainder,headerCount,HeaderReader.reads]

theorem stepMiddle23 (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (k j s count t : ℕ) (pre : List ℕ) (here : pre.length=j)
    (x : Script (List ℕ × Tree)) (z : Script Tree) (A : Prop)
    (onCut : ∀ (y : MiddleProgress k s t) a b,
      PairTurn f (pivotWins G k j s) false x (markCounts (y.run false) (y.history count pre)) a →
      PairTurn f (wins G true) false (y.run true) z b → A)
    (onPivot : ∀ (e : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate t .first))
      (inner : NodeCursor ℕ (Word ℕ) (pivotRemainder k s e)) a b,
      let y := fun side => inner.run side leaf (fun w => root.run side block (fun g => done (g w)))
      PairTurn f (pivotWins G k j s) false x (markCounts (y false) (count::(pre++[e]))) a →
      PairTurn f (wins G true) true (y true) z b → A)
    (y : MiddleProgress k s t) (a b : ℕ)
    (h₁ : PairTurn f (pivotWins G k j s) false x (markCounts (y.run false) (y.history count pre)) a)
    (h₂ : PairTurn f (wins G true) true (y.run true) z b) : A := by
  let L (v : Script Tree) := PairTurn f (wins G true) true v z
  let R (hist : List ℕ) (v : Script Tree) := PairTurn f (pivotWins G k j s) false x (markCounts v hist)
  have sr (hist) : BuilderStep f (R hist) := fun q last h =>
    rightTurnBuilder f (pivotWins G k j s) id x (fun v => markCounts (q v) hist) last h
  have pivotStep (e n : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate t .first))
      (inner : NodeCursor ℕ (Word ℕ) (List.replicate n .second ++ pivotRemainder k s e)) (aa bb : ℕ)
      (h₃ : R (count::(pre++[e])) (inner.run false leaf (fun w => root.run false block fun g => done (g w))) aa)
      (h₄ : L (inner.run true leaf (fun w => root.run true block fun g => done (g w))) bb) : A := by
    cases n with
    | zero => exact onPivot e root inner aa bb h₃ h₄
    | succ n =>
      obtain ⟨next,last,_,hl,hr⟩ := inner.soleLeaf true f hf L (R (count::(pre++[e])))
        (leftTurnBuilder f _ id z) (sr _) _ _ bb aa (max aa bb) h₄ h₃
      exact onCut (.pivot e n root next) last last hr hl
  cases y with
  | pivot e n root inner => exact pivotStep e n root inner a b h₁ h₂
  | earlier v =>
    obtain stop | more := v.advance f hf L (R (count::pre)) (leftTurnBuilder f _ id z) (sr _)
      (leftTurnArchitect f _ z) b a (max a b) h₂ h₁
    · obtain ⟨root,bb,aa,hl,hr⟩ := stop
      obtain ⟨e,r,tail,inner,last,_,_,_,_,hw,hv⟩ := openInsidePivotBlock G f hf k j s count pre here _ root
        x z aa bb (max aa bb) hr hl
      let c := inner.replan (show middleLeafLayout r e k s = List.replicate r .second ++ pivotRemainder k s e by
        simp [middleLeafLayout,pivotRemainder,List.append_assoc])
      exact pivotStep e r tail c last last hw hv
    · obtain ⟨next,last,_,_,hl,hr⟩ := more
      exact onCut (.earlier next) last last hr hl

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

abbrev FirstPivotCursor {G f d} (h : InsideHandoff G f d) :=
  NodeCursor ℕ (Word ℕ) (afterInsideShared h.k h.s h.m h.r)

abbrev firstRecorded {G f d} (h : InsideHandoff G f d) (x : FirstPivotCursor h) :=
  markCounts (x.run false leaf (h.resumeFirst false)) []

abbrev firstOther {G f d} (h : InsideHandoff G f d) (x : FirstPivotCursor h) :=
  x.run true leaf (h.resumeFirst true)

theorem nextMiddleAgainstPending {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : FirstPivotCursor h) (t : ℕ) (pre : List ℕ) (here : pre.length=h.j)
    (y : MiddleProgress h.k h.s t) (z : Script Tree) (need : Mandatory z) (a b : ℕ)
    (h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
      (markCounts (y.run false) (y.history h.count pre)) a)
    (h₂ : PairTurn f (wins G true) true (y.run true) z b) :
    ∃ (y' : MiddleProgress h.k h.s t) (aa bb : ℕ),
      PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
        (markCounts (y'.run false) (y'.history h.count pre)) aa ∧
      PairTurn f (wins G true) false (y'.run true) z bb := by
  apply stepMiddle23 G f hf h.k h.j h.s h.count t pre here (firstRecorded h x) z _ _ _ y a b h₁ h₂
  · exact fun v aa bb hl hr => ⟨v,aa,bb,hl,hr⟩
  · intro e root inner aa bb _ _ hr
    exact (insideNeedsTwo G f _ z bb (readyOneCut _ _ _ _ root inner) need hr).elim

theorem afterThirdShared {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : FirstPivotCursor h) (t : ℕ) (pre : List ℕ) (here : pre.length=h.j)
    (y : MiddleProgress h.k h.s t) (z z' : Script Tree) (plain : Plain z') (share : Transfers f z' z)
    (a b c : ℕ)
    (h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
      (markCounts (y.run false) (y.history h.count pre)) a)
    (h₂ : PairTurn f (wins G true) true (firstOther h x) z b)
    (h₃ : PairTurn f (wins G true) true (y.run true) z' c) : HasTriangle G := by
  apply stepMiddle23 G f hf h.k h.j h.s h.count t pre here _ z' _ _ _ y a c h₁ h₃
  · intro v aa bb _ hr
    exact (insideNeedsLast G f _ z' bb (fun hr hs => v.pending hr hs) plain hr).elim
  · intro e root inner aa bb _ hl hr
    have live := forgetPivotAfterHandoff G f h.k h.j h.s aa _ _ [] (h.count::(pre++[e])) false hl
    exact finishInsidePivot h hf x t (e-(h.k-h.s)) root inner z z' plain share aa b bb live h₂ hr

theorem runThirdPivotLeaves {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : FirstPivotCursor h) (t : ℕ) (pre : List ℕ) (here : pre.length=h.j)
    (q r n : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate q .first))
    (inner : NodeCursor ℕ (Word ℕ) (List.replicate n .second ++ .both :: List.replicate r .first))
    (y : MiddleProgress h.k h.s t) (a b c : ℕ)
    (h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
      (markCounts (y.run false) (y.history h.count pre)) a)
    (h₂ : PairTurn f (wins G true) false (firstOther h x)
      (inner.run false leaf (fun w => root.run false block (fun g => done (g w)))) b)
    (h₃ : PairTurn f (wins G true) false (y.run true)
      (inner.run true leaf (fun w => root.run true block (fun g => done (g w)))) c) : HasTriangle G := by
  let kz (side : Bool) (w : Word ℕ) := root.run side block fun g => done (g w)
  let L := PairTurn f (wins G true) false (firstOther h x)
  induction n generalizing y a b c with
  | zero =>
    obtain ⟨tail,last,_,hL,hR⟩ := inner.playLeaf f hf L (PairTurn f (wins G true) false (y.run true))
      (rightTurnBuilder f _ id _) (rightTurnBuilder f _ id _) (kz false) (kz true) b c (max a (max b c)) h₂ h₃
    have zero (n : ℕ) : headerCount true (List.replicate n .first) = 0 := by simp [headerCount,HeaderReader.reads]
    have plain := tail.plain true leaf (fun _ => trivial) (kz true) (fun _ =>
      root.plain true block (plainZeroNode leaf (fun _ => trivial)) _ (fun _ => trivial) (zero q)) (zero r)
    have share := tail.transferRun f true false leaf (transfersLeafTags f) (kz true) (kz false)
      (fun _ => root.transferRun f true false block (transfersBlockTags f) _ _ (fun _ _ hg => hg))
    exact afterThirdShared h hf x t pre here y _ _ plain share a last last h₁ hL hR
  | succ n ih =>
    obtain ⟨tail,last,_,hr,hl⟩ := inner.soleLeaf true f hf (PairTurn f (wins G true) false (y.run true)) L
      (rightTurnBuilder f _ id _) (rightTurnBuilder f _ id _) (kz true) (kz false) c b (max a (max b c)) h₃ h₂
    have need : Mandatory (tail.run true leaf (kz true)) := tail.mandatory true leaf (kz true)
      (by simp [headerCount,HeaderReader.reads]) (fun ms j hm n i lo hi _ _ h hs => laterLeafCut ms j hm n i lo hi h hs)
    obtain ⟨v,aa,cc,hv,hz⟩ := nextMiddleAgainstPending h hf x t pre here y _ need a last h₁ hr
    exact ih tail v aa last cc hv hl hz

theorem runThirdPivotBlock {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : FirstPivotCursor h) (t : ℕ) (pre : List ℕ) (here : pre.length=h.j)
    (q : ℕ) (z : NodeCursor (Word ℕ) Tree (.both :: List.replicate q .first))
    (y : MiddleProgress h.k h.s t) (a b c : ℕ)
    (h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
      (markCounts (y.run false) (y.history h.count pre)) a)
    (h₂ : PairTurn f (wins G true) false (firstOther h x) (z.run false block done) b)
    (h₃ : PairTurn f (wins G true) false (y.run true) (z.run true block done) c) : HasTriangle G := by
  let L := PairTurn f (wins G true) false (firstOther h x)
  let R := PairTurn f (wins G true) false (y.run true)
  have sl : BuilderStep f L := rightTurnBuilder f _ id _
  have sr : BuilderStep f R := rightTurnBuilder f _ id _
  obtain ⟨root,opt,_,hl,hr⟩ := z.split block (plainZeroNode leaf (fun _ => trivial)) f hf L R sl sr
    done done b c (max a (max b c)) h₂ h₃
  let kz (side : Bool) (w : Word ℕ) := root.run side block fun g => done (g w)
  obtain ⟨r,hm⟩ := hl
  obtain ⟨n,hn⟩ := hr
  have hm' : L ((node (r+1) leaf).bind (kz false)) (opt.getD b) := hm
  have hn' : R ((node (n+1) leaf).bind (kz true)) (opt.getD c) := hn
  let plan := List.replicate n HeaderReader.second ++ .both :: List.replicate r .first
  have cm : headerCount false plan = r+1 := by simp [plan,headerCount,HeaderReader.reads]
  have cn : headerCount true plan = n+1 := by simp [plan,headerCount,HeaderReader.reads]
  obtain ⟨marks,last,ms,sorted,H₁,H₂⟩ := synchronizeNodes f hf plan leaf leaf
    (fun s => L (s.bind (kz false))) (fun s => R (s.bind (kz true)))
    (fun lt aa H => sl (fun v => (lt v).bind (kz false)) aa H)
    (fun lt aa H => sr (fun v => (lt v).bind (kz true)) aa H)
    _ _ (max a (opt.getD (max b c))) (cm ▸ hm') (cn ▸ hn')
  let base : NodeCursor ℕ (Word ℕ) _ := NodeCursor.ofHeader marks last _ sorted
  let inner := base.replan ms
  have run (side : Bool) : inner.run side leaf (kz side) = (nodeBody leaf (headerIndices side marks) last).bind (kz side) :=
    NodeCursor.runOfHeader marks last _ sorted side leaf (kz side)
  exact runThirdPivotLeaves h hf x t pre here q r n root inner y a last last h₁
    (by change L (inner.run false leaf (kz false)) last; rwa [run])
    (by change R (inner.run true leaf (kz true)) last; rwa [run])

theorem runThirdPrefix {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (x : FirstPivotCursor h) (t : ℕ) (pre : List ℕ) (here : pre.length=h.j)
    (q : ℕ) (z : Exclusive true (.both :: List.replicate q .first))
    (y : MiddleProgress h.k h.s t) (a b c : ℕ)
    (h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (firstRecorded h x)
      (markCounts (y.run false) (y.history h.count pre)) a)
    (h₂ : PairTurn f (wins G true) false (firstOther h x) (z.run false) b)
    (h₃ : PairTurn f (wins G true) false (y.run true) (z.run true) c) : HasTriangle G := by
  let L := PairTurn f (wins G true) false (firstOther h x)
  let R := PairTurn f (wins G true) false (y.run true)
  obtain stop | more := z.advance f hf R L (rightTurnBuilder f _ id _) (rightTurnBuilder f _ id _)
    (rightTurnArchitect f _ _) c b (max a (max b c)) h₃ h₂
  · obtain ⟨root,cc,bb,hr,hl⟩ := stop
    exact runThirdPivotBlock h hf x t pre here q root y a bb cc h₁ hl hr
  · obtain ⟨next,last,dec,_,hr,hl⟩ := more
    obtain ⟨v,aa,cc,hv,hz⟩ := nextMiddleAgainstPending h hf x t pre here y _
      (fun h hs => mandatoryExclusiveBoth true _ next h hs) a last h₁ hr
    exact runThirdPrefix h hf x t pre here q next v aa last cc hv hl hz
termination_by z.rank
decreasing_by exact dec

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem realizeInsideHandoff {G f d} (h : InsideHandoff G f d) (hf : StrictMono f)
    (win : (game.score (wins G true)).outcome f true) : HasTriangle G := by
  obtain ⟨pre,x,y,a,b,c,here,_,h₁,h₂,h₃⟩ := h.reachSharedCut hf
  let t := h.count-(h.j+1)
  let start : MiddleProgress h.k h.s t := .earlier (.atRoot d (y.replan
    (by simp [middleFromPivot,soleReader,t,List.append_assoc])))
  obtain ⟨v,aa,cc,hv,hw⟩ := nextMiddleAgainstPending h hf x t pre here start positiveTree
    (fun h hs => positiveTreeMandatory h hs) a c h₁ h₃
  have neutral : Neutral f (firstOther h x) := by
    apply neutralBind
    · apply neutralChildren
      intro i
      cases decide (i ∈ headerIndices true x.marks) <;> exact fun _ => trivial
    · intro _
      exact neutralBind _ _ _ (neutralChildren f _ (fun _ => neutralBlock f _) _ _) fun _ => trivial
  obtain tri | ⟨r,n,zs,total,hplan,sorted,hx,hy⟩ := thirdRootFromCuts G f hf true win
    (firstOther h x) (v.run true) b cc (max aa (max b cc)) neutral h₂ hw
  · exact tri
  let base : NodeCursor (Word ℕ) Tree _ := NodeCursor.ofHeader zs total _ sorted
  let z : Exclusive true (.both :: List.replicate r .first) := .atRoot n (base.replan
    (by simpa [thirdRootLayout,soleReader,List.append_assoc] using hplan))
  have run (p : Bool) : z.run p = nodeBody block (headerIndices p zs) total := by
    change (NodeCursor.ofHeader zs total _ sorted).run p block done = _
    rw [NodeCursor.runOfHeader,bindDone]
  exact runThirdPrefix h hf x t pre here r z v aa total total hv (by rwa [run]) (by rwa [run])

theorem insideTriangle (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (h : LeftWin f G true (node (d+1) block) 0) : HasTriangle G := by
  obtain tri | ⟨g,hg,⟨stage⟩⟩ := insideFirstHandoff G f hf d h
  · exact tri
  have win : (game.score (wins G true)).outcome f true := ⟨d+1,h⟩
  exact realizeInsideHandoff stage (hf.comp hg) (PairGame.outcomeSubsequence _ _ _ hg true win)

theorem triangle (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ) (b : Bool)
    (h : ((increasing ((node (d+1) block).interleave tree) 0).score (wins G b)).outcome f true) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  cases b with
  | false => exact outsideTriangle G f hf d h
  | true => exact insideTriangle G f hf d h

end Erdos591Proof.HeightTwoGame

