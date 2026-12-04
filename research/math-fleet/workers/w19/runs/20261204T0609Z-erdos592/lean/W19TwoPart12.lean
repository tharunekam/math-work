/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart11


namespace Erdos591Proof.HeightTwoGame
open Script

-- Once 12 has committed counts through the pivot block, its partial
-- history determines the offset and gives enough leaves for the shared cut.
theorem pivotAtBlockAllocation (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (k j s last count e : ℕ) (pre : List ℕ) (here : pre.length = j)
    (p : Script (List ℕ × Tree)) (q : Script Tree) (left : Bool)
    (h : PairTurn f (pivotWins G k j s) left p (markCounts q (count :: (pre ++ [e]))) last) :
    s = (pre.map (·+1)).sum ∧ s ≤ k ∧ k-s < e+1 := by
  obtain ⟨_,⟨ds,y⟩,_,_,_,_,hw,_,hr,_,_⟩ := completePairPosition f _ (fun h => h)
    (if left then p else cut p) (markCounts q (count :: (pre ++ [e]))) last h
  obtain ⟨_,u,m,tail,hd,hj,hs,_,lo,hi⟩ := hw.2.2
  have hist := (readCountHistory _ _ hr).2
  rw [hd] at hist
  have eq := (List.cons.inj hist).2
  change u ++ m::tail = (pre ++ [e]) ++ _ at eq
  rw [List.append_assoc,List.singleton_append] at eq
  have len : u.length = pre.length := hj.symm.trans here.symm
  have hpre := congrArg (List.take pre.length) eq
  simp only [← len,List.take_left] at hpre
  have hup : u = pre := by
    simpa only [len,List.take_left] using hpre
  subst u
  have htail := List.append_cancel_left eq
  have he := (List.cons.inj htail).1
  exact ⟨hs,lo,by omega⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- Only the unconsumed marks occur in the cursor. Thus reading a marked
-- child deletes exactly one reader tag, independent of the size of the gap.
structure NodeCursor (A V : Type) (plan : List HeaderReader) where
  start : ℕ
  len : ℕ
  put : Tuple A len → V
  marks : List (HeaderReader × ℕ)
  roles : marks.map Prod.fst = plan
  lower : ∀ j ∈ marks.map Prod.snd, start ≤ j
  ordered : (marks.map Prod.snd ++ [start+len]).Pairwise (· < ·)

def NodeCursor.run {A V B : Type} {plan : List HeaderReader} (c : NodeCursor A V plan)
    (side : Bool) (child : Bool → Script A) (k : V → Script B) : Script B :=
  childRun (fun j => child (decide (j ∈ headerIndices side c.marks))) c.len c.start c.put k

theorem childrenCongrFrom {A : Type} (p q : ℕ → Script A)
    (n i : ℕ) (he : ∀ j, i ≤ j → p j = q j) : children p n i = children q n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [children,he i le_rfl,ih (i+1) (fun j hj => he j (by omega))]

theorem headerTailMem (head : HeaderReader) (idx j : ℕ) (xs : List (HeaderReader × ℕ))
    (b : Bool) (hne : j ≠ idx) :
    j ∈ headerIndices b ((head,idx)::xs) ↔ j ∈ headerIndices b xs := by
  cases h : head.reads b <;> simp [headerIndices,h,hne]

theorem headerHeadTest (rd : HeaderReader) (idx : ℕ) (xs : List (HeaderReader × ℕ))
    (b : Bool) (h : idx ∉ xs.map Prod.snd) :
    decide (idx ∈ headerIndices b ((rd,idx)::xs)) = rd.reads b := by
  cases e : rd.reads b with
  | false =>
    have he : headerIndices b ((rd,idx)::xs) = headerIndices b xs := by simp [headerIndices,e]
    simp [he,show idx ∉ headerIndices b xs from fun ht => h (headerMemValues b xs idx ht)]
  | true =>
    have he : headerIndices b ((rd,idx)::xs) = idx :: headerIndices b xs := by simp [headerIndices,e]
    simp [he]

theorem NodeCursor.split {A V B C : Type} {rd : HeaderReader} {rest : List HeaderReader}
    (c : NodeCursor A V (rd::rest)) (child : Bool → Script A) (plain : Plain (child false))
    (f : ℕ → ℕ) (hf : StrictMono f) (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run false child u) a) (hr : R (c.run true child v) b) :
    ∃ (tail : NodeCursor A (A → V) rest) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧
      L ((child (rd.reads false)).bind (fun x => tail.run false child (fun g => u (g x)))) (opt.getD a) ∧
      R ((child (rd.reads true)).bind (fun x => tail.run true child (fun g => v (g x)))) (opt.getD b) := by
  obtain ⟨i,len,put,marks,roles,lower,ordered⟩ := c
  cases marks with
  | nil => cases roles
  | cons pair marks =>
    obtain ⟨rd',idx⟩ := pair
    obtain ⟨rfl,tailRoles⟩ := List.cons.inj roles
    let xs := (rd',idx)::marks
    let p (b : Bool) (j : ℕ) := child (decide (j ∈ headerIndices b xs))
    have lo := lower idx List.mem_cons_self
    have above := (List.pairwise_cons.mp ordered).1
    have hi := above (i+len) (List.mem_append_right _ List.mem_cons_self)
    have gap (b : Bool) (j : ℕ) (hj : j < idx) : j ∉ headerIndices b xs := by
      intro h
      rcases List.mem_cons.mp (headerMemValues b _ _ h) with h | h
      · omega
      · exact hj.asymm (above _ (List.mem_append_left _ h))
    have fine (j : ℕ) (_ : i ≤ j) (hj : j < idx) : Plain (p false j) ∧ p false j = p true j := by
      simpa [p,gap false j hj,gap true j hj] using plain
    obtain ⟨n,put',opt,hn,hclock,hp,hq⟩ := playChildPrefix f hf L R stepL stepR
      (p false) (p true) len i idx lo hi.le fine put u v a b floor hl hr
    cases n with
    | zero => omega
    | succ n =>
      let tail : NodeCursor A (A → V) rest :=
        ⟨idx+1,n,(fun ys x => put' (toLex (x,ys))),marks,tailRoles,
          (fun j hj => above _ (List.mem_append_left _ hj)),by
            rw [show idx+1+n = i+len by omega]
            exact (List.pairwise_cons.mp ordered).2⟩
      have hd (b : Bool) : p b idx = child (rd'.reads b) := congrArg child
        (headerHeadTest rd' idx marks b (fun h => lt_irrefl _ (above _ (List.mem_append_left _ h))))
      have rem (b : Bool) : children (p b) n (idx+1) =
          children (fun j => child (decide (j ∈ headerIndices b marks))) n (idx+1) := by
        apply childrenCongrFrom
        intro j hj
        simp only [p,xs,headerTailMem rd' idx j marks b (by omega)]
      rw [childRunSucc,hd] at hp hq
      simp only [childRun,rem] at hp hq
      exact ⟨tail,opt,hclock,hp,hq⟩

theorem NodeCursor.finish {A V B C : Type} (c : NodeCursor A V [])
    (child : Bool → Script A) (plain : Plain (child false))
    (f : ℕ → ℕ) (hf : StrictMono f) (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run false child u) a) (hr : R (c.run true child v) b) :
    ∃ (x : V) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧ L (u x) (opt.getD a) ∧ R (v x) (opt.getD b) := by
  obtain ⟨i,n,put,marks,roles,_,_⟩ := c
  have empty : marks = [] := by simpa using roles
  subst marks
  let p := (children (fun _ => child false) n i).bind fun xs => done (put xs)
  have hp : Plain p := plainBind _ _ (plainChildren _ _ _ (fun _ _ => plain)) fun _ => trivial
  apply synchronizePlain f hf p hp u v L R stepL stepR a b floor
  · simpa [p,bindAssocScript,Script.bind,NodeCursor.run,childRun,headerIndices] using hl
  · simpa [p,bindAssocScript,Script.bind,NodeCursor.run,childRun,headerIndices] using hr

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script Filter

def NodeCursor.map {A V W : Type} {plan : List HeaderReader}
    (c : NodeCursor A V plan) (g : V → W) : NodeCursor A W plan :=
  { c with put := g ∘ c.put }

theorem NodeCursor.runMap {A V W B : Type} {rs : List HeaderReader}
    (c : NodeCursor A V rs) (g : V → W) (side : Bool) (child : Bool → Script A)
    (k : W → Script B) :
    (c.map g).run side child k = c.run side child (fun x => k (g x)) := rfl

-- Running this operation repeatedly follows exactly the tags in a leaf
-- header. Each step may use new game positions and a new global clock.
theorem NodeCursor.playLeaf {V B C : Type} {rd : HeaderReader} {rs : List HeaderReader}
    (c : NodeCursor ℕ V (rd::rs)) (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run false leaf u) a) (hr : R (c.run true leaf v) b) :
    ∃ (tail : NodeCursor ℕ V rs) (last : ℕ), floor < last ∧
      L (cutIf (rd.reads false) (tail.run false leaf u)) last ∧
      R (cutIf (rd.reads true) (tail.run true leaf v)) last := by
  obtain ⟨tail,opt,hs,hp,hq⟩ := c.split leaf (fun _ => trivial) f hf L R stepL stepR
    u v a b floor hl hr
  have fresh : ∀ᶠ k in atTop, opt.getD floor < f k :=
    (eventually_gt_atTop _).mono fun k hk => hk.trans_le (hf.id_le k)
  obtain ⟨k,hk,hp',hq'⟩ := (fresh.and ((stepL _ _ hp).and (stepR _ _ hq))).exists
  refine ⟨tail.map (fun g => g (f k)),f k,?_,?_,?_⟩
  · cases opt with
    | none => exact hk
    | some t => exact (hs t rfl).trans hk
  · rw [NodeCursor.runMap]
    cases he : rd.reads false <;> simpa only [he,leaf,cutIf,Script.bind,Bool.false_eq_true,
      if_false,if_true] using hp'
  · rw [NodeCursor.runMap]
    cases he : rd.reads true <;> simpa only [he,leaf,cutIf,Script.bind,Bool.false_eq_true,
      if_false,if_true] using hq'

-- The initial cursor records all of the numbers allocated by the node
-- header; successful opening requires no assumption about their spacing.
def NodeCursor.ofHeader {A : Type} (xs : List (HeaderReader × ℕ)) (total floor : ℕ)
    (h : (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·)) :
    NodeCursor A (Word A) (xs.map Prod.fst) where
  start := 1
  len := total
  put := fun ys => ⟨total,ys⟩
  marks := xs
  roles := rfl
  lower := fun j hj => (Nat.zero_le floor).trans_lt
    ((List.pairwise_cons.mp h).1 j (List.mem_append_left _ hj))
  ordered := by
    obtain ⟨ha,_,hu⟩ := List.pairwise_append.mp (List.pairwise_cons.mp h).2
    apply List.pairwise_append.mpr
    refine ⟨ha,by simp,?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    have := hu i hi total List.mem_cons_self
    omega

theorem NodeCursor.runOfHeader {A B : Type} (xs : List (HeaderReader × ℕ)) (total floor : ℕ)
    (h : (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·)) (b : Bool)
    (child : Bool → Script A) (k : Word A → Script B) :
    (NodeCursor.ofHeader xs total floor h).run b child k =
      (nodeBody child (headerIndices b xs) total).bind k := by
  simp only [NodeCursor.ofHeader,NodeCursor.run,childRun,nodeBody,bindAssocScript,Script.bind]
  rfl

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem forcesMono {A : Type} (f : ℕ → ℕ) (p : Script A) (P Q : A → Prop)
    (imp : ∀ x, P x → Q x) (h : Force f P p) : Force f Q p := by
  induction p with
  | done => exact imp _ h
  | cut p ih => exact ih h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih _ hi⟩
  | builder t ih => exact h.mono fun _ hi => ih _ hi

theorem keepTrue {A : Type} (f : ℕ → ℕ) (p : Script A) : Keep f (fun _ => True) p := by
  induction p with
  | done => trivial
  | cut p ih => exact ih
  | architect t ih => exact ih
  | builder t ih => exact Filter.Eventually.of_forall fun i => ih _

-- After Tree 1 has made all its 12 cuts, its eventual choice of x
-- guarantees enough completions of Tree 2 adjacent to x. Store this
-- promise in game 13 while it continues building x with Tree 3.
def outsidePromise (G : SimpleGraph Tree) (f : ℕ → ℕ) (y : Script Tree)
    (z : Option (Tree × Tree × Bool)) : Prop :=
  wins G false z ∧ pairProperty (fun x => Force f (G.Adj x) y) (fun _ => True) z

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem forgetPivotAfterHandoff (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (k j s a : ℕ) (x y : Script Tree) (xs ys : List ℕ) (active : Bool)
    (h : PairTurn f (pivotWins G k j s) active (markCounts x xs) (markCounts y ys) a) :
    PairTurn f (wins G true) active x y a := by
  let p := if active then x else cut x
  let raw := (markCounts p xs).interleave (markCounts y ys)
  have he : (if active then markCounts x xs else cut (markCounts x xs)) = markCounts p xs := by
    cases active <;> rfl
  change ((increasing ((if active then markCounts x xs else cut (markCounts x xs)).interleave _) a).score
    _).outcome f true at h
  rw [he] at h
  have hw : ((increasing raw a).score (wins G true ∘ forgetCounts)).outcome f true := by
    apply strengthenClocked f (pivotWins G k j s) _ id raw a _ h
    rintro ⟨⟨_,v⟩,⟨_,w⟩,b⟩ _ hv _ _
    exact ⟨hv.1,hv.2.1⟩
  rw [← LabelledGame.scoreMapLabel,mapIncreasing forgetCounts rfl,show raw = _ from rfl,
    interleaveCounts] at hw
  exact hw

def insidePromise (G : SimpleGraph Tree) (f : ℕ → ℕ) (y : Script Tree)
    (z : Option (Tree × Tree × Bool)) : Prop :=
  wins G true z ∧ pairProperty (fun _ => True) (fun w => Force f (fun v => G.Adj v w) y) z

theorem absorbInside23 (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (y z x z' : Script Tree) (active : Bool) (a b : ℕ)
    (hz : NoCuts z) (share : Transfers f z z')
    (h₂ : PairTurn f (wins G true) false y z a)
    (h₁ : PairTurn f (wins G true) active x z' b) :
    PairTurn f (insidePromise G f y) active x z' b := by
  have hw := noCutsRight y z hz (wins G true) id f a h₂
  have hz' : Keep f (fun w => Force f (fun v => G.Adj v w) y) z' :=
    share _ (forcesMono f z _ _ (fun w hw => forcesMono f y _ _ (fun _ h => h.1) hw) hw)
  exact retainEndpointRestrictions f x z' active b _ _ _ (keepTrue f x) hz' h₁

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem positiveCountAtCut (G : SimpleGraph Tree) (f : ℕ → ℕ) (inside : Bool)
    (win : (game.score (wins G inside)).outcome f true) (p : Script Tree) (last : ℕ)
    (hp : Neutral f p) (h : PairTurn f (wins G inside) false p tree last) :
    (∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨
      ∃ r, PairTurn f (wins G inside) false p (node (r+1) block) last := by
  obtain ⟨r,hr⟩ := h
  cases r with
  | succ r => exact Or.inr ⟨r,hr⟩
  | zero =>
    let good (v : Tree) := Force f (fun x => wins G inside (some (x,v,true))) p
    have hg : Force f good tree := ⟨0,noCutsRight p (node 0 block)
      (noCutsNode _ (noCutsNode leaf (fun _ => trivial))) (wins G inside) id f last hr⟩
    obtain ⟨y,z,hy,hz,hyz⟩ := winningEdgeWithin G f inside win good good hg hg
    obtain ⟨x,hxy,hxz⟩ := neutralCompatible p f hp _ _ hy hz
    exact Or.inl ⟨x,y,z,hxy.1,hxz.1,hyz⟩

theorem thirdRootFromCuts (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (inside : Bool) (win : (game.score (wins G inside)).outcome f true)
    (p q : Script Tree) (a b floor : ℕ) (hp : Neutral f p)
    (h₁ : PairTurn f (wins G inside) false p tree a)
    (h₂ : PairTurn f (wins G inside) false q positiveTree b) :
    (∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨
    ∃ (r t : ℕ) (xs : List (HeaderReader × ℕ)) (total : ℕ),
      xs.map Prod.fst = thirdRootLayout r t inside ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      PairTurn f (wins G inside) false p (nodeBody block (headerIndices false xs) total) total ∧
      PairTurn f (wins G inside) false q (nodeBody block (headerIndices true xs) total) total := by
  obtain tri | ⟨r,hr⟩ := positiveCountAtCut G f inside win p a hp h₁
  · exact Or.inl tri
  obtain ⟨t,ht⟩ := h₂
  exact Or.inr ⟨r,t,openThirdRoot G f hf inside p q r t a b floor hr ht⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- Open a singly marked block and advance immediately to its first leaf
-- switch. The inactive decoration reads that whole prefix without a cut.
theorem NodeCursor.firstExclusive {V B C : Type} {rd : HeaderReader} {rs : List HeaderReader}
    (c : NodeCursor (Word ℕ) V (rd :: rs)) (f : ℕ → ℕ) (hf : StrictMono f)
    (sole : rd = .first ∨ rd = .second)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R)
    (archL : rd.reads false = true → ArchitectStep L) (archR : rd.reads true = true → ArchitectStep R)
    (u : V → Script B) (v : V → Script C) (a b floor : ℕ)
    (hl : L (c.run false block u) a) (hr : R (c.run true block v) b) :
    ∃ (remaining : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → V) rs)
      (inner : NodeCursor ℕ (Word ℕ) (List.replicate remaining rd)) (last : ℕ),
      floor < last ∧
      L (cutIf (rd.reads false) (inner.run false leaf
        (fun x => root.run false block (fun g => u (g x))))) last ∧
      R (cutIf (rd.reads true) (inner.run true leaf
        (fun x => root.run true block (fun g => v (g x))))) last := by
  obtain ⟨root,opt,hs,hp,hq⟩ := c.split block (plainZeroNode leaf (fun _ => trivial))
    f hf L R stepL stepR u v a b floor hl hr
  let k (w : Word ℕ) := root.run false block (fun g => u (g w))
  let l (w : Word ℕ) := root.run true block (fun g => v (g w))
  have choose {X : Type} (S : Script X → ℕ → Prop) (b : Bool) (arch : b = true → ArchitectStep S)
      (k' : Word ℕ → Script X) (clock : ℕ) (h : S ((block b).bind k') clock) :
      ∃ m, (0 < m ↔ b = true) ∧ S ((node m leaf).bind k') clock := by
    cases b with
    | true => exact chooseBlockCount S (arch rfl) true k' clock h
    | false => exact ⟨0,by simp,h⟩
  obtain ⟨m,hm,hp'⟩ := choose L _ archL k _ hp
  obtain ⟨r,hr',hq'⟩ := choose R _ archR l _ hq
  have counts : ∃ n, headerCount false (List.replicate (n+1) rd) = m ∧
      headerCount true (List.replicate (n+1) rd) = r := by
    rcases sole with rfl | rfl
    · simp [HeaderReader.reads] at hm hr'
      exact ⟨m-1,by simp [headerCount,HeaderReader.reads]; omega,
        by simp [headerCount,HeaderReader.reads,hr']⟩
    · simp [HeaderReader.reads] at hm hr'
      exact ⟨r-1,by simp [headerCount,HeaderReader.reads,hm],
        by simp [headerCount,HeaderReader.reads]; omega⟩
  obtain ⟨n,hm',hr''⟩ := counts
  let plan := List.replicate (n+1) rd
  obtain ⟨xs,total,layout,sorted,h₁,h₂⟩ := synchronizeNodes f hf plan leaf leaf
    (fun p => L (p.bind k)) (fun p => R (p.bind l))
    (fun t last h => stepL (fun z => (t z).bind k) last h)
    (fun t last h => stepR (fun z => (t z).bind l) last h) _ _ (opt.getD floor)
    (hm' ▸ hp') (hr'' ▸ hq')
  have liftC {ts : List HeaderReader} (c' : NodeCursor ℕ (Word ℕ) ts)
      (eq : ts = rd :: List.replicate n rd)
      (w₁ : L (c'.run false leaf k) total) (w₂ : R (c'.run true leaf l) total) :
      ∃ (inner : NodeCursor ℕ (Word ℕ) (List.replicate n rd)) (last : ℕ), total < last ∧
        L (cutIf (rd.reads false) (inner.run false leaf k)) last ∧
        R (cutIf (rd.reads true) (inner.run true leaf l)) last := by
    subst ts
    exact c'.playLeaf f hf L R stepL stepR k l total total total w₁ w₂
  obtain ⟨inner,last,ht,h₃,h₄⟩ := liftC (NodeCursor.ofHeader xs total _ sorted)
    (layout.trans (List.replicate_succ ..)) (by rwa [NodeCursor.runOfHeader])
    (by rwa [NodeCursor.runOfHeader])
  have hflo := (List.pairwise_cons.mp sorted).1 total (List.mem_append_right _ List.mem_cons_self)
  refine ⟨n,root,inner,last,?_,h₃,h₄⟩
  cases opt with
  | none => exact hflo.trans ht
  | some z => exact (hs z rfl).trans (hflo.trans ht)

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def soleReader (side : Bool) : HeaderReader := if side then .second else .first

theorem NodeCursor.soleLeaf {V B C : Type} (side : Bool) {rs : List HeaderReader}
    (c : NodeCursor ℕ V (soleReader side :: rs)) (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run side leaf u) a) (hr : R (c.run (!side) leaf v) b) :
    ∃ (tail : NodeCursor ℕ V rs) (last : ℕ), floor < last ∧
      L (cut (tail.run side leaf u)) last ∧ R (tail.run (!side) leaf v) last := by
  cases side with
  | false => exact c.playLeaf f hf L R stepL stepR u v a b floor hl hr
  | true =>
    obtain ⟨t,z,ht,hR,hL⟩ := c.playLeaf f hf R L stepR stepL v u b a floor hr hl
    exact ⟨t,z,ht,hL,hR⟩

-- A phase with arbitrarily many alternating cuts in one main game.
-- Each spectator game reads its own endpoint as it is built, retaining
-- its own winning condition and clock while the other endpoint moves.
theorem playAlternatingLeaves {U V A B C D : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × B × Bool) → Prop) (hb : ¬ P none)
    (S : Script C → ℕ → Prop) (T : Script D → ℕ → Prop)
    (stepS : BuilderStep f S) (stepT : BuilderStep f T)
    (sx sy : Bool) (n : ℕ) (xs ys : List HeaderReader)
    (kx : U → Script A) (ky : V → Script B) (ux : U → Script C) (uy : V → Script D)
    (x : NodeCursor ℕ U (List.replicate n (soleReader sx) ++ xs))
    (y : NodeCursor ℕ V (List.replicate n (soleReader sy) ++ ys))
    (a b c floor : ℕ)
    (h : PairTurn f P false (x.run sx leaf kx) (y.run sy leaf ky) a)
    (hS : S (x.run (!sx) leaf ux) b) (hT : T (y.run (!sy) leaf uy) c) :
    ∃ (x' : NodeCursor ℕ U xs) (y' : NodeCursor ℕ V ys) (last b' c' : ℕ),
      (0 < n → floor < last) ∧
      PairTurn f P false (x'.run sx leaf kx) (y'.run sy leaf ky) last ∧
      S (x'.run (!sx) leaf ux) b' ∧ T (y'.run (!sy) leaf uy) c' := by
  induction n generalizing a b c floor with
  | zero => exact ⟨x,y,a,b,c,by omega,h,hS,hT⟩
  | succ n ih =>
    obtain ⟨y',m,hm,h',ht⟩ := y.soleLeaf sy f hf (PairTurn f P false (x.run sx leaf kx))
      T (rightTurnBuilder f P hb _) stepT ky uy a c floor h hT
    obtain ⟨x',l,hl,h'',hs⟩ := x.soleLeaf sx f hf (fun p => PairTurn f P true p (y'.run sy leaf ky))
      S (leftTurnBuilder f P hb _) stepS kx ux m b m h' hS
    cases n with
    | zero => exact ⟨x',y',l,l,m,fun _ => hm.trans hl,h'',hs,ht⟩
    | succ n =>
      obtain ⟨v,w,z,bs,cs,hz,hp,hv,hw⟩ := ih x' y' l l m l h'' hs ht
      exact ⟨v,w,z,bs,cs,fun _ => (hm.trans hl).trans (hz (by omega)),hp,hv,hw⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

def InsideHandoff.firstTree {G f d} (h : InsideHandoff G f d) (side : Bool) : Script Tree :=
  childRun (leafRun (headerIndices side h.leaves)) h.len (h.idx+1) h.pack
    (remainingBlocks (headerIndices side ((HeaderReader.both,h.mark)::h.rest)) h.mark h.n h.put)

theorem InsideHandoff.blockLeOffset {G f d} (h : InsideHandoff G f d) : h.j ≤ h.s := by
  obtain ⟨_,⟨ds,_⟩,_,_,_,_,hw,_,_,_,_⟩ := completePairPosition f (pivotWins G h.k h.j h.s)
    id (cut (markCounts (h.firstTree false) [])) _ h.size h.game12
  obtain ⟨_,pre,_,_,_,hj,hs,_,_,_⟩ := hw.2.2
  have len (l : List ℕ) : l.length ≤ (l.map (·+1)).sum := by
    induction l with
    | nil => exact le_rfl
    | cons x t ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa only [hj,hs] using len pre

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem countsBuilderBind {A B : Type} (p : Script A) (hp : BuilderScript p)
    (k : A → Script B) (ns : List ℕ) :
    markCounts (p.bind k) ns = p.bind (fun x => markCounts (k x) ns) := by
  induction p with
  | done => rfl
  | architect => exact hp.elim
  | cut t ih => exact congrArg cut (ih hp)
  | builder t ih => exact congrArg builder (funext fun i => ih i (hp i))

theorem buildersBind {A B : Type} (p : Script A) (hp : BuilderScript p)
    (k : A → Script B) (hk : ∀ x, BuilderScript (k x)) : BuilderScript (p.bind k) := by
  induction p with
  | done => exact hk _
  | cut t ih => exact ih hp
  | architect => exact hp.elim
  | builder t ih => exact fun i => ih i (hp i)

theorem buildersLeaves (ms : List ℕ) (n i : ℕ) : BuilderScript (children (leafRun ms) n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    apply buildersBind
    · intro v
      by_cases h : i ∈ ms <;> simp [h,BuilderScript]
    · intro x
      exact buildersBind _ (ih _) _ fun _ => trivial

theorem NodeCursor.countsLeaves {V A : Type} {plan : List HeaderReader} (c : NodeCursor ℕ V plan)
    (b : Bool) (k : V → Script A) (ns : List ℕ) :
    markCounts (c.run b leaf k) ns = c.run b leaf (fun x => markCounts (k x) ns) :=
  countsBuilderBind _ (buildersLeaves _ _ _) _ ns

-- Each singly marked 12 block updates the Architect history exactly once,
-- before its leaf header is allocated. The unmarked 23 view keeps the same
-- arity and reads every physical leaf in the block.
theorem openRecordedMiddleBlock (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option ((List ℕ × Tree) × (List ℕ × Tree) × Bool) → Prop) (hb : ¬ P none)
    (rs : List HeaderReader) (root : NodeCursor (Word ℕ) Tree (.first :: rs))
    (p : Script (List ℕ × Tree)) (past : List ℕ) (opp : Script Tree) (a b floor : ℕ)
    (hl : PairTurn f P false p (markCounts (root.run false block done) past) a)
    (hr : PairTurn f (wins G true) true (root.run true block done) opp b) :
    ∃ (e : ℕ) (tail : NodeCursor (Word ℕ) (Word ℕ → Tree) rs)
      (c : NodeCursor ℕ (Word ℕ) (List.replicate (e+1) HeaderReader.first)) (last : ℕ),
      let y := fun side => c.run side leaf fun w => tail.run side block fun g => done (g w)
      floor < last ∧ PairTurn f P false p (markCounts (y false) (past ++ [e])) last ∧
      PairTurn f (wins G true) true (y true) opp last := by
  let L (hist : List ℕ) (q : Script Tree) := PairTurn f P false p (markCounts q hist)
  let R (q : Script Tree) := PairTurn f (wins G true) true q opp
  have step (hist) : BuilderStep f (L hist) := fun t last h =>
    rightTurnBuilder f P hb p (fun v => markCounts (t v) hist) last h
  have sr : BuilderStep f R := leftTurnBuilder f _ id opp
  obtain ⟨tail,opt,hs,hp,hq⟩ := root.split block (plainZeroNode leaf (fun _ => trivial))
    f hf (L past) R (step past) sr done done a b floor hl hr
  let k (b : Bool) (w : Word ℕ) := tail.run b block (fun g => done (g w))
  obtain ⟨e,he⟩ := hp
  let plan := List.replicate (e+1) HeaderReader.first
  have he' : L (past ++ [e]) ((node (e+1) leaf).bind (k false)) (opt.getD a) := he
  have hq' : R ((node 0 leaf).bind (k true)) (opt.getD b) := hq
  obtain ⟨xs,total,hplan,sorted,h₁,h₂⟩ := synchronizeNodes f hf plan leaf leaf
    (fun q => L (past ++ [e]) (q.bind (k false))) (fun q => R (q.bind (k true)))
    (fun t last h => step _ (fun v => (t v).bind (k false)) last h)
    (fun t last h => sr (fun v => (t v).bind (k true)) last h)
    (opt.getD a) (opt.getD b) (opt.getD floor)
    (by simpa [plan,headerCount,HeaderReader.reads] using he')
    (by simpa [plan,headerCount,HeaderReader.reads] using hq')
  let base : NodeCursor ℕ (Word ℕ) _ := NodeCursor.ofHeader xs total _ sorted
  let c : NodeCursor ℕ (Word ℕ) plan := {base with roles := hplan}
  have run (b : Bool) : c.run b leaf (k b) = (nodeBody leaf (headerIndices b xs) total).bind (k b) :=
    NodeCursor.runOfHeader xs total _ sorted b leaf (k b)
  have hl' : L (past ++ [e]) (c.run false leaf (k false)) total := by rwa [run]
  have hr' : R (c.run true leaf (k true)) total := by rwa [run]
  refine ⟨e,tail,c,total,?_,hl',hr'⟩
  have bound := (List.pairwise_cons.mp sorted).1 total (List.mem_append_right _ List.mem_cons_self)
  cases opt with
  | none => exact bound
  | some z => exact (hs z rfl).trans bound

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def NodeCursor.replan {A V : Type} {p q : List HeaderReader} (c : NodeCursor A V p) (h : p=q) :
    NodeCursor A V q := {c with roles := c.roles.trans h}

theorem pivotPrefixBudget (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (k j s last count : ℕ) (pre : List ℕ) (before : pre.length ≤ j)
    (p : Script (List ℕ × Tree)) (q : Script Tree)
    (h : PairTurn f (pivotWins G k j s) false p (markCounts q (count :: pre)) last) :
    ∃ missing : List ℕ, pre.length + missing.length = j ∧
      (pre.map (·+1)).sum + (missing.map (·+1)).sum = s := by
  obtain ⟨_,⟨ds,y⟩,_,_,_,_,hw,_,hr,_,_⟩ := completePairPosition f _ (fun h => h)
    (cut p) (markCounts q (count :: pre)) last h
  obtain ⟨_,u,m,tail,hd,hj,hs,_,_,_⟩ := hw.2.2
  have hist := (readCountHistory _ _ hr).2
  rw [hd] at hist
  have eq := (List.cons.inj hist).2
  change u ++ m::tail = pre ++ _ at eq
  have htake := congrArg (List.take pre.length) eq
  rw [List.take_append_of_le_length (before.trans_eq hj),List.take_left] at htake
  obtain ⟨rem,he⟩ : ∃ rem, pre ++ rem = u :=
    ⟨u.drop pre.length,by simpa only [htake] using List.take_append_drop pre.length u⟩
  subst u
  exact ⟨rem,by simpa using hj.symm,by simpa using hs.symm⟩

-- Finish the unmarked end of a middle block while preserving an arbitrary
-- previously chosen prefix of the recorded 12 history.
theorem finishMiddleBlock (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option ((List ℕ × Tree) × (List ℕ × Tree) × Bool) → Prop) (hb : ¬ P none)
    (rs : List HeaderReader) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) rs)
    (c : NodeCursor ℕ (Word ℕ) []) (p : Script (List ℕ × Tree)) (past : List ℕ)
    (opp : Script Tree) (a b floor : ℕ)
    (hl : PairTurn f P false p (c.run false leaf (fun w =>
      markCounts (root.run false block (fun g => done (g w))) past)) a)
    (hr : PairTurn f (wins G true) true (c.run true leaf (fun w =>
      root.run true block (fun g => done (g w)))) opp b) :
    ∃ (tail : NodeCursor (Word ℕ) Tree rs) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧
      PairTurn f P false p (markCounts (tail.run false block done) past) (opt.getD a) ∧
      PairTurn f (wins G true) true (tail.run true block done) opp (opt.getD b) := by
  obtain ⟨w,opt,hs,hL,hR⟩ := c.finish leaf (fun _ => trivial) f hf (PairTurn f P false p)
    (fun q => PairTurn f (wins G true) true q opp) (rightTurnBuilder f _ hb p)
    (leftTurnBuilder f _ id opp) _ _ a b floor hl hr
  exact ⟨root.map (fun g => g w),opt,hs,hL,hR⟩

end Erdos591Proof.HeightTwoGame
