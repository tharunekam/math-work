/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart12


namespace Erdos591Proof.HeightTwoGame
open Script

-- Run every marked middle block preceding the pivot. The final return of
-- 12 is the first switch of 13. No future Architect count is fixed in
-- this argument: the recorded winning payoff bounds each new count.
theorem runInsideBeforePivot {V C : Type} (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (k j s count : ℕ) (xs rs : List HeaderReader) (kx : V → Script (List ℕ × Tree))
    (ux : V → Script C) (S : Script C → ℕ → Prop) (stepS : BuilderStep f S)
    (opp : Script Tree) (blocks rem : ℕ) (pre : List ℕ)
    (number : pre.length + (blocks+1) = j) (budget : (pre.map (·+1)).sum + (rem+1) = s)
    (x : NodeCursor ℕ V (List.replicate rem .first ++ .both :: xs))
    (y : NodeCursor (Word ℕ) Tree (List.replicate (blocks+1) .first ++ rs))
    (a b c floor : ℕ)
    (h : PairTurn f (pivotWins G k j s) false (x.run false leaf kx)
      (markCounts (y.run false block done) (count::pre)) a)
    (hx : S (x.run true leaf ux) b)
    (hy : PairTurn f (wins G true) true (y.run true block done) opp c) :
    ∃ (past : List ℕ) (v : NodeCursor ℕ V xs) (w : NodeCursor (Word ℕ) Tree rs)
      (a' b' c' : ℕ), past.length = j ∧ (past.map (·+1)).sum = s ∧ floor < a' ∧
      PairTurn f (pivotWins G k j s) false (v.run false leaf kx)
        (markCounts (w.run false block done) (count::past)) a' ∧
      S (cut (v.run true leaf ux)) b' ∧ PairTurn f (wins G true) true (w.run true block done) opp c' := by
  let P := pivotWins G k j s
  let T (q : Script Tree) := PairTurn f (wins G true) true q opp
  have st : BuilderStep f T := leftTurnBuilder f _ id opp
  induction blocks generalizing rem pre a b c floor
  all_goals
    obtain ⟨e,root,inner,last,hfresh,hw,hT⟩ := openRecordedMiddleBlock G f hf P id _ y
      (x.run false leaf kx) (count::pre) opp a c floor h hy
    let next := pre ++ [e]
    have nlen : next.length = pre.length+1 := by simp [next]
    have nsum : (next.map (·+1)).sum = (pre.map (·+1)).sum + (e+1) := by simp [next]
    let K (w : Word ℕ) := markCounts (root.run false block (fun g => done (g w))) (count::next)
    let U (w : Word ℕ) := root.run true block (fun g => done (g w))
    have live : PairTurn f P false (x.run false leaf kx) (inner.run false leaf K) last := by
      rwa [← NodeCursor.countsLeaves]
    obtain ⟨missing,mlen,msum⟩ := pivotPrefixBudget G f k j s last count next (by omega)
      (x.run false leaf kx) _ hw
  case zero =>
    have hnil : missing = [] := List.length_eq_zero_iff.mp (by omega)
    subst missing
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at msum mlen
    have er : e = rem := by omega
    subst rem
    let inner' := inner.replan (show List.replicate (e+1) HeaderReader.first =
        List.replicate e (soleReader false) ++ [.first] by simp [soleReader,List.replicate_succ'])
    obtain ⟨v,w,a₀,b₀,c₀,_,hp,hs,ht⟩ := playAlternatingLeaves f hf P id S T stepS st
      false false e (.both::xs) [.first] kx K ux U x inner' last b last last live hx hT
    obtain ⟨w',z,hz,hp',ht'⟩ := w.soleLeaf false f hf (PairTurn f P false (v.run false leaf kx))
      T (rightTurnBuilder f P id _) st K U a₀ c₀ (max last (max a₀ (max b₀ c₀))) hp ht
    obtain ⟨v',t,htz,hp'',hs'⟩ := v.playLeaf f hf
      (fun p => PairTurn f P true p (w'.run false leaf K)) S (leftTurnBuilder f P id _)
      stepS kx ux z b₀ z hp' hs
    obtain ⟨w'',opt,hopt,H₁,H₂⟩ := finishMiddleBlock G f hf P id rs root w' (v'.run false leaf kx)
      (count::next) opp t z t hp'' ht'
    refine ⟨next,v',w'',_,t,_,by omega,msum,?_,H₁,hs',H₂⟩
    have hft := ((hfresh.trans_le (le_max_left _ _)).trans hz).trans htz
    cases opt with
    | none => exact hft
    | some u => exact hft.trans (hopt u rfl)
  case succ blocks ih =>
    have pos : 0 < (missing.map (·+1)).sum := by
      cases missing with
      | nil => simp at mlen; omega
      | cons v vs => simp
    let r := rem-(e+1)
    have splitCount : rem = (e+1)+r := by dsimp [r]; omega
    let x' := x.replan (show List.replicate rem HeaderReader.first ++ .both :: xs =
        List.replicate (e+1) (soleReader false) ++ (List.replicate r .first ++ .both::xs) by
          conv_lhs => rw [splitCount,List.replicate_add,List.append_assoc]
          rfl)
    let w' := inner.replan (List.append_nil _).symm
    obtain ⟨v,w,a₀,b₀,c₀,hz,hp,hs,ht⟩ := playAlternatingLeaves f hf P id S T stepS st
      false false (e+1) _ [] kx K ux U x' w' last b last last live hx hT
    let now := max a₀ (max b₀ c₀)
    obtain ⟨w'',opt,hopt,H₁,H₂⟩ := finishMiddleBlock G f hf P id _ root w (v.run false leaf kx)
      (count::next) opp a₀ c₀ now hp ht
    let nextFloor := max now (opt.getD now)
    obtain ⟨past,xx,yy,a',b',c',hNum,hSum,hA,h₁,h₂,h₃⟩ :=
      ih r next (by omega) (by omega) v w'' _ b₀ _ nextFloor H₁ hs H₂
    have hfa := hfresh.trans (hz (by omega))
    exact ⟨past,xx,yy,a',b',c',hNum,hSum,((hfa.trans_le (le_max_left ..)).trans_le
      (le_max_left ..)).trans hA,h₁,h₂,h₃⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

-- Re-enter a block at the physical index immediately following the first
-- consumed mark. All future child scripts can forget that earlier index.
theorem cursorAfterFirst {V : Type} (marks : List (HeaderReader × ℕ)) (rd : HeaderReader)
    (rs : List HeaderReader) (idx len : ℕ) (put : Tuple ℕ len → V)
    (roles : marks.map Prod.fst = rd::rs) (head : (marks.map Prod.snd).head? = some idx)
    (sorted : (0 :: (marks.map Prod.snd ++ [idx+len])).Pairwise (· < ·)) :
    ∃ c : NodeCursor ℕ V rs, ∀ {B : Type} (b : Bool) (k : V → Script B),
      c.run b leaf k = childRun (leafRun (headerIndices b marks)) len (idx+1) put k := by
  cases marks with
  | nil => cases roles
  | cons x marks =>
    obtain ⟨tag,m⟩ := x
    obtain ⟨rfl,hroles⟩ := List.cons.inj roles
    have he : m = idx := Option.some.inj head
    subst m
    obtain ⟨bound,ord⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2
    let c : NodeCursor ℕ V rs := ⟨idx+1,len,put,marks,hroles,
      fun j hj => bound j (List.mem_append_left _ hj),by
        obtain ⟨hm,_,hb⟩ := List.pairwise_append.mp ord
        apply List.pairwise_append.mpr
        refine ⟨hm,by simp,?_⟩
        intro j hj z hz
        obtain rfl := List.mem_singleton.mp hz
        have := hb j hj (idx+len) List.mem_cons_self
        omega⟩
    refine ⟨c,?_⟩
    intro B b k
    unfold NodeCursor.run childRun
    apply congrArg (fun p : Script (Tuple ℕ len) => p.bind (fun ys => k (put ys)))
    apply childrenCongrFrom
    intro j hj
    change idx+1 ≤ j at hj
    simp only [c,leafRun,headerTailMem tag idx j marks b (by omega)]

def afterInsideShared (k s m r : ℕ) : List HeaderReader :=
  List.replicate (k-s) .first ++ List.replicate r .second ++ List.replicate (m-k) .first

def middleFromPivot (count d j : ℕ) : List HeaderReader :=
  List.replicate d .second ++ [.both] ++ List.replicate (count-(j+1)) .first

theorem insideLayoutParts (s k m r : ℕ) :
    insideLeafLayout s (k+1) m r =
      List.replicate s .first ++ .both :: afterInsideShared k s m r := by
  simp only [insideLeafLayout,afterInsideShared,List.append_assoc,List.cons_append,List.nil_append]
  rw [show k+1-s-1 = k-s by omega,show m+1-(k+1) = m-k by omega]

def InsideHandoff.resumeFirst {G f d} (h : InsideHandoff G f d) (side : Bool)
    (w : Word ℕ) : Script Tree :=
  remainingBlocks (headerIndices side ((HeaderReader.both,h.mark)::h.rest)) h.mark h.n h.put w

theorem InsideHandoff.reachSharedCut {G f d} (h : InsideHandoff G f d) (hf : StrictMono f) :
    ∃ (pre : List ℕ) (x : NodeCursor ℕ (Word ℕ) (afterInsideShared h.k h.s h.m h.r))
      (y : NodeCursor (Word ℕ) Tree (middleFromPivot h.count d h.j)) (a b c : ℕ),
      pre.length = h.j ∧ (pre.map (·+1)).sum = h.s ∧
      PairTurn f (pivotWins G h.k h.j h.s) false
        (markCounts (x.run false leaf (h.resumeFirst false)) []) (markCounts (y.run false block done) (h.count::pre)) a ∧
      PairTurn f (wins G true) false (x.run true leaf (h.resumeFirst true)) tree b ∧
      PairTurn f (wins G true) true (y.run true block done) positiveTree c := by
  let base : NodeCursor (Word ℕ) Tree _ := NodeCursor.ofHeader h.middle h.size h.last h.middleClock
  let tail := middleFromPivot h.count d h.j
  let finish := afterInsideShared h.k h.s h.m h.r
  have rootPlan : h.middle.map Prod.fst = List.replicate h.j .first ++ tail := by
    simpa [tail,middleFromPivot,insideMiddleLayout,List.append_assoc] using h.middleOrder
  let y : NodeCursor (Word ℕ) Tree (List.replicate h.j .first ++ tail) := base.replan rootPlan
  have yr (b : Bool) : y.run b block done = nodeBody block (headerIndices b h.middle) h.size := by
    change (NodeCursor.ofHeader h.middle h.size h.last h.middleClock).run b block done = _
    rw [NodeCursor.runOfHeader,bindDone]
  let K (w : Word ℕ) := markCounts (h.resumeFirst false w) []
  have hp := h.game12
  have hq := h.game13
  have hz := h.game23
  rw [← yr] at hp hz
  have layout : h.leaves.map Prod.fst = List.replicate h.s .first ++ .both::finish :=
    h.leafOrder.trans (insideLayoutParts ..)
  rcases Nat.eq_zero_or_pos h.s with he | hspos
  ·
    have hj : h.j = 0 := Nat.eq_zero_of_le_zero (he ▸ h.blockLeOffset)
    rw [he] at layout hq
    obtain ⟨v,hv⟩ := cursorAfterFirst h.leaves .both finish h.idx h.len h.pack layout h.firstLeafIndex h.leafClock
    let w : NodeCursor (Word ℕ) Tree tail := y.replan (by rw [hj]; rfl)
    refine ⟨[],v,w,h.size,h.last,h.size,by simp [hj],by simp [he],?_,?_,hz⟩
    · rw [hv]
      exact hp
    · rw [hv]
      exact hq
  · let n := h.s-1
    have he : h.s = n+1 := by dsimp [n]; omega
    have hpos : 0 < h.j := by
      obtain ⟨missing,hn,hs⟩ := pivotPrefixBudget G f h.k h.j h.s h.size h.count [] (Nat.zero_le _)
        (markCounts (h.firstTree false) []) _ hp
      cases missing with
      | nil => simp at hs; omega
      | cons => simp at hn; omega
    let blocks := h.j-1
    have hnum : blocks+1 = h.j := by dsimp [blocks]; omega
    rw [he,List.replicate_succ,List.cons_append] at layout
    obtain ⟨v,hv⟩ := cursorAfterFirst h.leaves .first _ h.idx h.len h.pack layout h.firstLeafIndex h.leafClock
    let w := y.replan (show List.replicate h.j .first ++ tail =
      List.replicate (blocks+1) .first ++ tail by rw [hnum])
    let S := LeftWin f G true
    have h₁ : PairTurn f (pivotWins G h.k h.j h.s) false (v.run false leaf K)
        (markCounts (w.run false block done) (h.count::[])) h.size := by
      rw [show v.run false leaf K = markCounts (v.run false leaf (h.resumeFirst false)) [] from
        (v.countsLeaves false (h.resumeFirst false) []).symm,hv]
      exact hp
    have h₂ : S (v.run true leaf (h.resumeFirst true)) h.last := by
      rw [hv]
      simp only [he,Nat.succ_ne_zero,decide_false,cutIf,Bool.false_eq_true,if_false] at hq
      exact hq
    obtain ⟨pre,xx,yy,a,b,c,hl,hs,_,H₁,H₂,H₃⟩ := runInsideBeforePivot G f hf h.k h.j h.s h.count
      finish tail K (h.resumeFirst true) S (leftWinStep f G true) positiveTree blocks n []
      (by simpa using hnum) (by simp [he]) v w h.size h.last h.size h.size h₁ h₂ hz
    exact ⟨pre,xx,yy,a,b,c,hl,hs,by simpa only [NodeCursor.countsLeaves] using H₁,H₂,H₃⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script Filter

def middleLeafLayout (r e k s : ℕ) : List HeaderReader :=
  List.replicate r .second ++ List.replicate (k-s) .first ++ [.both] ++
    List.replicate (e-(k-s)) .first

-- At the pivot block the two new Architect counts are independent. The
-- stored 12 history determines precisely which of its leaves also ends 23.
theorem openInsidePivotBlock (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (k j s count : ℕ) (pre : List ℕ) (here : pre.length = j)
    (rs : List HeaderReader) (y : NodeCursor (Word ℕ) Tree (.both :: rs))
    (x : Script (List ℕ × Tree)) (z : Script Tree) (a b floor : ℕ)
    (h : PairTurn f (pivotWins G k j s) false x (markCounts (y.run false block done) (count::pre)) a)
    (h' : PairTurn f (wins G true) true (y.run true block done) z b) :
    ∃ (e r : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) rs)
      (inner : NodeCursor ℕ (Word ℕ) (middleLeafLayout r e k s)) (last : ℕ),
      let kY := fun side w => root.run side block fun g => done (g w)
      s = (pre.map (·+1)).sum ∧ s ≤ k ∧ k-s ≤ e ∧ floor < last ∧
      PairTurn f (pivotWins G k j s) false x
        (markCounts (inner.run false leaf (kY false)) (count :: (pre ++ [e]))) last ∧
      PairTurn f (wins G true) true (inner.run true leaf (kY true)) z last := by
  let P := pivotWins G k j s
  let L (hist : List ℕ) (q : Script Tree) := PairTurn f P false x (markCounts q hist)
  let R (p : Script Tree) := PairTurn f (wins G true) true p z
  have sl (hist) : BuilderStep f (L hist) := fun t last h =>
    rightTurnBuilder f P id x (fun v => markCounts (t v) hist) last h
  have sr : BuilderStep f R := leftTurnBuilder f _ id z
  obtain ⟨root,opt,hs,hl,hr⟩ := y.split block (plainZeroNode leaf (fun _ => trivial))
    f hf (L (count::pre)) R (sl _) sr done done a b floor h h'
  let ky (b : Bool) (w : Word ℕ) := root.run b block (fun g => done (g w))
  obtain ⟨e,he⟩ := hl
  obtain ⟨r,hw⟩ := hr
  have h₁ : L (count :: (pre ++ [e])) ((node (e+1) leaf).bind (ky false)) (opt.getD a) := he
  have h₂ : R ((node (r+1) leaf).bind (ky true)) (opt.getD b) := hw
  obtain ⟨hsum,hsk,hke⟩ := pivotAtBlockAllocation G f k j s (opt.getD a) count e pre here x _ false h₁
  let plan := middleLeafLayout r e k s
  have hfirst : headerCount false plan = e+1 := by
    simp [plan,middleLeafLayout,headerCount,HeaderReader.reads]
    omega
  have hsecond : headerCount true plan = r+1 := by simp [plan,middleLeafLayout,headerCount,HeaderReader.reads]
  obtain ⟨xs,total,hplan,sorted,H₁,H₂⟩ := synchronizeNodes f hf plan leaf leaf
    (fun p => L (count::(pre++[e])) (p.bind (ky false))) (fun p => R (p.bind (ky true)))
    (fun t last h => sl _ (fun v => (t v).bind (ky false)) last h)
    (fun t last h => sr (fun v => (t v).bind (ky true)) last h)
    _ _ (opt.getD floor) (hfirst ▸ h₁) (hsecond ▸ h₂)
  let base : NodeCursor ℕ (Word ℕ) _ := NodeCursor.ofHeader xs total _ sorted
  let inner := base.replan hplan
  have run (b : Bool) : inner.run b leaf (ky b) = (nodeBody leaf (headerIndices b xs) total).bind (ky b) :=
    NodeCursor.runOfHeader xs total _ sorted b leaf (ky b)
  refine ⟨e,r,root,inner,total,hsum,hsk,by omega,?_,?_,?_⟩
  · have hfloor := (List.pairwise_cons.mp sorted).1 total (List.mem_append_right _ List.mem_cons_self)
    cases opt with
    | none => exact hfloor
    | some t => exact (hs t rfl).trans hfloor
  · change L _ (inner.run false leaf (ky false)) total
    rwa [run]
  · change R (inner.run true leaf (ky true)) total
    rwa [run]

-- The last 23 mark can occur after several more 12 returns within the
-- pivot block. Run those returns and issue the final shared value once.
theorem handoffInsidePivot {U V : Type} (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (n : ℕ) (xs ys : List HeaderReader) (x : NodeCursor ℕ U (List.replicate n .first ++ xs))
    (y : NodeCursor ℕ V (List.replicate n .first ++ .both::ys))
    (kx ux : U → Script Tree) (ky uy : V → Script Tree) (z z' : Script Tree) (a b c floor : ℕ)
    (h₁ : PairTurn f (wins G true) false (x.run false leaf kx) (y.run false leaf ky) a)
    (h₂ : PairTurn f (wins G true) true (x.run true leaf ux) z b)
    (h₃ : PairTurn f (wins G true) true (y.run true leaf uy) z' c) :
    ∃ (v : NodeCursor ℕ U xs) (w : NodeCursor ℕ V ys) (b' last : ℕ), floor < last ∧
      PairTurn f (wins G true) true (v.run false leaf kx) (w.run false leaf ky) last ∧
      PairTurn f (wins G true) true (v.run true leaf ux) z b' ∧
      PairTurn f (wins G true) false (w.run true leaf uy) z' last := by
  let S (x : Script Tree) := PairTurn f (wins G true) true x z
  let T (y : Script Tree) := PairTurn f (wins G true) true y z'
  obtain ⟨v,w,a',b',c',_,h,hv,hw⟩ := playAlternatingLeaves f hf (wins G true) id S T
    (leftTurnBuilder f _ id z) (leftTurnBuilder f _ id z') false false n xs (.both::ys)
    kx ky ux uy x y a b c floor h₁ h₂ h₃
  let top := max floor (max a' (max b' c'))
  obtain ⟨w',last,hf',hl,hr⟩ := w.playLeaf f hf (PairTurn f (wins G true) false (v.run false leaf kx))
    T (rightTurnBuilder f _ id _) (leftTurnBuilder f _ id z') ky uy a' c' top h hw
  exact ⟨v,w',b',last,(le_max_left ..).trans_lt hf',hl,hv,hr⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

-- A prefix of blocks marked by just one game, possibly already inside
-- its first block. The remaining root tags describe the next phase.
inductive Exclusive (side : Bool) (rest : List HeaderReader) where
  | atRoot (n : ℕ) (root : NodeCursor (Word ℕ) Tree (List.replicate n (soleReader side) ++ rest))
  | inBlock (n m : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) (List.replicate n (soleReader side) ++ rest))
      (inner : NodeCursor ℕ (Word ℕ) (List.replicate m (soleReader side)))

def Exclusive.run {side rest} : Exclusive side rest → Bool → Script Tree
  | .atRoot _ root, b => root.run b block done
  | .inBlock _ _ root inner, b => inner.run b leaf (fun w => root.run b block (fun g => done (g w)))

def Exclusive.rank {side rest} : Exclusive side rest → ℕ × ℕ
  | .atRoot n _ => (n,0)
  | .inBlock n m _ _ => (n,m+1)

theorem NodeCursor.firstSolo {rs : List HeaderReader} (side : Bool)
    (c : NodeCursor (Word ℕ) Tree (soleReader side :: rs)) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script Tree → ℕ → Prop) (stepL : BuilderStep f L) (stepR : BuilderStep f R)
    (arch : ArchitectStep L) (a b floor : ℕ)
    (hl : L (c.run side block done) a) (hr : R (c.run (!side) block done) b) :
    ∃ (m : ℕ) (root : NodeCursor (Word ℕ) (Word ℕ → Tree) rs)
      (inner : NodeCursor ℕ (Word ℕ) (List.replicate m (soleReader side))) (last : ℕ),
      let q := fun side => inner.run side leaf (fun w => root.run side block (fun g => done (g w)))
      floor < last ∧ L (cut (q side)) last ∧ R (q (!side)) last := by
  cases side with
  | false =>
    exact c.firstExclusive f hf (Or.inl rfl) L R stepL stepR (fun _ => arch)
      (fun h => Bool.noConfusion h) done done a b floor hl hr
  | true =>
    obtain ⟨m,u,v,last,hs,hR,hL⟩ := c.firstExclusive f hf (Or.inr rfl) R L stepR stepL
      (fun h => Bool.noConfusion h) (fun _ => arch) done done b a floor hr hl
    exact ⟨m,u,v,last,hs,hL,hR⟩

def Exclusive.Next {side rs} (q : Exclusive side rs) (L R : Script Tree → ℕ → Prop) (floor : ℕ) :=
  (∃ (root : NodeCursor (Word ℕ) Tree rs) (a b : ℕ), L (root.run side block done) a ∧
    R (root.run (!side) block done) b) ∨
  ∃ (next : Exclusive side rs) (last : ℕ),
    Prod.Lex (· < ·) (· < ·) next.rank q.rank ∧ floor < last ∧
    L (cut (next.run side)) last ∧ R (next.run (!side)) last

theorem Exclusive.advance {side rs} (q : Exclusive side rs) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script Tree → ℕ → Prop) (stepL : BuilderStep f L) (stepR : BuilderStep f R)
    (arch : ArchitectStep L) (a b floor : ℕ) (hl : L (q.run side) a) (hr : R (q.run (!side)) b) :
    q.Next L R floor := by
  have rootStep (n : ℕ) (root : NodeCursor (Word ℕ) Tree (List.replicate (n+1) (soleReader side) ++ rs))
      (a b floor : ℕ) (h₁ : L (root.run side block done) a) (h₂ : R (root.run (!side) block done) b) :
      ∃ (next : Exclusive side rs) (last : ℕ), next.rank.1 = n ∧ floor < last ∧
        L (cut (next.run side)) last ∧ R (next.run (!side)) last := by
    obtain ⟨m,tail,inner,last,hs,hL,hR⟩ := root.firstSolo side f hf L R stepL stepR arch a b floor h₁ h₂
    exact ⟨.inBlock n m tail inner,last,rfl,hs,hL,hR⟩
  cases q with
  | atRoot n c =>
    cases n with
    | zero => exact Or.inl ⟨c,a,b,hl,hr⟩
    | succ n =>
      obtain ⟨next,last,he,hs,hL,hR⟩ := rootStep n c a b floor hl hr
      exact Or.inr ⟨next,last,Prod.Lex.left _ _ (by change next.rank.1 < n+1; omega),hs,hL,hR⟩
  | inBlock n m root inner =>
    cases m with
    | succ m =>
      obtain ⟨tail,last,hs,hL,hR⟩ := inner.soleLeaf side f hf L R stepL stepR _ _ a b floor hl hr
      exact Or.inr ⟨.inBlock n m root tail,last,Prod.Lex.right _ (Nat.lt_succ_self _),hs,hL,hR⟩
    | zero =>
      obtain ⟨w,opt,hs,hL,hR⟩ := inner.finish leaf (fun _ => trivial) f hf
        (if side then R else L) (if side then L else R)
        (by cases side <;> first | exact stepL | exact stepR)
        (by cases side <;> first | exact stepL | exact stepR)
        (fun w => root.run false block (fun g => done (g w)))
        (fun w => root.run true block (fun g => done (g w)))
        (if side then b else a) (if side then a else b) floor
        (by cases side <;> first | exact hl | exact hr) (by cases side <;> first | exact hl | exact hr)
      let tail := root.map (fun g => g w)
      have ha : L (tail.run side block done) (opt.getD a) := by cases side <;> first | exact hL | exact hR
      have hb : R (tail.run (!side) block done) (opt.getD b) := by cases side <;> first | exact hR | exact hL
      cases n with
      | zero => exact Or.inl ⟨tail,_,_,ha,hb⟩
      | succ n =>
        obtain ⟨next,last,he,hz,h₁,h₂⟩ := rootStep n tail _ _ (max floor (opt.getD floor)) ha hb
        exact Or.inr ⟨next,last,Prod.Lex.left _ _ (by change next.rank.1 < n+1; omega),
          (le_max_left ..).trans_lt hz,h₁,h₂⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def Mandatory {A : Type} (p : Script A) :=
  ∀ {s x}, Reads p s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) → 0 < s.count .cut

theorem mandatoryAfter {A B : Type} (p : Script A) (k : A → Script B)
    (h : ∀ x, Mandatory (k x)) : Mandatory (p.bind k) := by
  intro s x hr hs
  obtain ⟨v,_,_,hl,htail,rfl⟩ := splitRead p k hr
  have ht := h v htail (separateSorted _ _ hs).2
  rw [List.count_append]
  omega

theorem laterLeafCut (ms : List ℕ) (j : ℕ) (hj : j ∈ ms) (n i : ℕ)
    (lo : i ≤ j) (hi : j < i+n) {s x} (hr : Reads (children (leafRun ms) n i) s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) : 0 < s.count .cut := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    obtain ⟨v,u,w,hu,hw,rfl⟩ := splitRead (leafRun ms i) _ hr
    by_cases e : i=j
    · subst i
      simp only [leafRun,hj,decide_true,leaf,if_true] at hu
      cases hu with
      | builder hval => cases hval with | cut hval => cases hval; simp
    · obtain ⟨z,w₁,w₂,hz,_,rfl⟩ := splitRead (children (leafRun ms) n (i+1)) _ hw
      have := ih (i+1) (by omega) (by omega) hz (separateSorted _ _ (separateSorted _ _ hs).2).1
      simp only [List.count_append]
      omega

theorem NodeCursor.mandatory {A V B : Type} {rs : List HeaderReader} (c : NodeCursor A V rs)
    (side : Bool) (child : Bool → Script A) (k : V → Script B)
    (marked : 0 < headerCount side rs)
    (hit : ∀ (ms : List ℕ) (j : ℕ), j ∈ ms → ∀ n i, i ≤ j → j < i+n →
      Mandatory (children (fun l => child (decide (l ∈ ms))) n i)) :
    Mandatory (c.run side child k) := by
  have length := headerIndicesLength side c.marks
  rw [c.roles] at length
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (l := headerIndices side c.marks)
    (by intro h; rw [h] at length; simp at length; omega)
  have mem := headerMemValues side c.marks j hj
  have lo := c.lower _ mem
  have hi := (List.pairwise_append.mp c.ordered).2.2 j mem _ List.mem_cons_self
  intro s x hr hs
  obtain ⟨_,u,w,hu,_,rfl⟩ := splitRead (children _ c.len c.start) _ hr
  have := hit _ _ hj _ _ lo hi hu (separateSorted _ _ hs).1
  rw [List.count_append]
  omega

theorem NodeCursor.plain {A V B : Type} {rs : List HeaderReader} (c : NodeCursor A V rs)
    (side : Bool) (child : Bool → Script A) (h : Plain (child false)) (k : V → Script B)
    (hk : ∀ v, Plain (k v)) (hem : headerCount side rs = 0) : Plain (c.run side child k) := by
  have len := headerIndicesLength side c.marks
  rw [c.roles,hem] at len
  have hn := List.length_eq_zero_iff.mp len
  apply plainBind
  · apply plainChildren
    intro j _
    simpa [hn] using h
  · exact fun _ => hk _

theorem noCutsRead {A : Type} (p : Script A) (hp : NoCuts p)
    {s : List Event} {v : A} (hr : Reads p s v) : s.count .cut = 0 := by
  induction hr with
  | done => rfl
  | cut => exact hp.elim
  | builder hr ih | architect hr ih => simpa using ih (hp _)

theorem outsideNeedsReturn (G : SimpleGraph Tree) (f : ℕ → ℕ) (p q : Script Tree)
    (a : ℕ) (hp : Plain p) (hq : Mandatory q) (h : PairTurn f (wins G false) true p q a) : False := by
  obtain ⟨_,_,_,l,r,s,hw,hl,hr,weave,hs⟩ := completePairPosition f _ id p q a h
  obtain ⟨_,rfl⟩ := hw
  have bal := weave.cutBalance
  have hc := noCutsRead p (plainNoCuts _ hp) hl
  have sorted : (0 :: s.filterMap Event.number).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun j hj => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp hs).1 j hj),(List.pairwise_cons.mp hs).2⟩
  have ht := hq hr (sorted.sublist (weave.localNumbers.2.cons_cons 0))
  change l.count .cut + 0 = r.count .cut + 0 at bal
  omega

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem NodeCursor.transferRun {A V B : Type} {rs : List HeaderReader} (c : NodeCursor A V rs)
    (f : ℕ → ℕ) (p q : Bool) (child : Bool → Script A)
    (base : ∀ b t, Transfers f (child b) (child t)) (k l : V → Script B)
    (hk : ∀ v, Transfers f (k v) (l v)) :
    Transfers f (c.run p child k) (c.run q child l) :=
  transfersChildRun f _ _ _ _ _ _ _ (fun _ _ => base _ _) hk

theorem transfersBlockTags (f : ℕ → ℕ) (p q : Bool) : Transfers f (block p) (block q) := by
  cases p <;> cases q
  · exact transfersBlocks f [] [] 0
  · exact transfersBlocks f [] [0] 0
  · exact transfersBlocks f [0] [] 0
  · exact transfersBlocks f [0] [0] 0

theorem transfersLeafTags (f : ℕ → ℕ) (p q : Bool) : Transfers f (leaf p) (leaf q) := by
  cases p <;> cases q <;> exact fun _ h => h

theorem Exclusive.transfer {side rs} (q : Exclusive side rs) (f : ℕ → ℕ) (b c : Bool) :
    Transfers f (q.run b) (q.run c) := by
  cases q with
  | atRoot n root => exact root.transferRun f _ _ block (transfersBlockTags f) _ _ fun _ _ h => h
  | inBlock n m root inner =>
    exact inner.transferRun f _ _ leaf (transfersLeafTags f) _ _
      (fun w => root.transferRun f _ _ block (transfersBlockTags f) _ _ fun _ _ h => h)

theorem outsideRightExhausted (G : SimpleGraph Tree) (f : ℕ → ℕ) (p q : Script Tree)
    (Q : Tree → Tree → Prop) (last : ℕ) (hq : NoCuts q)
    (h : PairTurn f (fun z => wins G false z ∧ (∀ w, z = some w → Q w.1 w.2.1)) true p q last) :
    Force f (fun x => Force f (fun y => G.Adj x y ∧ Q x y) q) p := by
  let P (z : Option (Tree × Tree × Bool)) := wins G false z ∧ (∀ w, z = some w → Q w.1 w.2.1)
  induction p generalizing last with
  | done x =>
    exact forcesMono f q (fun y => P (some (x,y,false))) _ (fun y h => ⟨h.1.1,h.2 _ rfl⟩)
      (finishForce q _ P (fun h => h.1.elim) f last h)
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,ih n last hn⟩
  | builder t ih => exact ((leftTurnBuilder f P (fun h => h.1.elim) q) t last h).mono fun _ hi => ih _ _ hi
  | cut t ih =>
    have hw := noCutsRight t q hq P (fun h => h.1.elim) f last h
    obtain ⟨y,hy⟩ := forceWitness _ _ _ hw
    obtain ⟨x,hx⟩ := forceWitness _ _ _ hy
    exact Bool.noConfusion hx.1.2

theorem absorbOutsideRight (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (x y x' z : Script Tree) (a b : ℕ) (hy : NoCuts y) (share : Transfers f x x')
    (h₁ : PairTurn f (wins G false) true x y a) (h₂ : PairTurn f (wins G false) true x' z b) :
    PairTurn f (outsidePromise G f y) true x' z b := by
  have hw : PairTurn f (fun v => wins G false v ∧ (∀ w, v = some w → True)) true x y a := by
    apply strengthenClocked f _ _ id _ a _ h₁
    exact fun _ _ h _ _ => ⟨h,by simp⟩
  have H := outsideRightExhausted G f x y (fun _ _ => True) a hy hw
  have hx := share _ (forcesMono f x _ _ (fun u hu => forcesMono f y _ _ (fun _ h => h.1) hu) H)
  exact retainEndpointRestrictions f x' z true b _ _ _ hx (keepTrue f z) h₂

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

abbrev HasTriangle (G : SimpleGraph Tree) := ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

theorem walkLeft {P : Option (Tree × Tree × Bool) → Prop} (f : ℕ → ℕ) (hb : ¬ P none)
    (q : Script Tree) (A : Prop)
    (doneCase : ∀ x a, PairTurn f P true (done x) q a → A)
    (cutCase : ∀ p a, PairTurn f P false p q a → A) (p : Script Tree) (a : ℕ)
    (h : PairTurn f P true p q a) : A := by
  induction p generalizing a with
  | done x => exact doneCase x a h
  | cut p => exact cutCase p a h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih i _ hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := (leftTurnBuilder f P hb q t a h).exists
    exact ih _ _ hi

theorem outsideLeftDone (G : SimpleGraph Tree) (f : ℕ → ℕ) (x : Tree)
    (y z y' z' : Script Tree) (a b : ℕ) (hy : Transfers f y y') (hz : Transfers f z z')
    (h : PairTurn f (outsidePromise G f y) true (done x) z a)
    (h' : PairTurn f (wins G false) false y' z' b) : HasTriangle G := by
  have hx := finishForce z (fun w => some (x,w,false)) (outsidePromise G f y) (fun h => h.1.elim) f a h
  obtain ⟨w,hw⟩ := forceWitness _ _ _ hx
  have hv := hz _ (forcesMono f z _ _ (fun w h => h.1.1) hx)
  exact ⟨x,closeRemainingPair G f x y' z' false false b (hy _ hw.2.1) hv h'⟩

theorem completeOutside13 (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (y y' : Script Tree) (hy : Transfers f y y') (t : ℕ) (z : Exclusive false (List.replicate t .second))
    (x : Script Tree) (a b : ℕ)
    (h₁ : PairTurn f (outsidePromise G f y) false x (z.run false) a)
    (h₂ : PairTurn f (wins G false) false y' (z.run true) b) : HasTriangle G := by
  let P := outsidePromise G f y
  let L := PairTurn f P false x
  let R := PairTurn f (wins G false) false y'
  obtain stop | more := z.advance f hf L R (rightTurnBuilder f P (fun h => h.1.elim) x)
    (rightTurnBuilder f _ id y') (rightTurnArchitect f P x) a b (max a b) h₁ h₂
  · obtain ⟨root,aa,_,hl,_⟩ := stop
    have plain := root.plain false block (plainZeroNode leaf (fun _ => trivial)) done
      (fun _ => trivial) (by simp [headerCount,HeaderReader.reads])
    have bad := noCutsRight x _ (plainNoCuts _ plain) P (fun h => h.1.elim) f aa hl
    obtain ⟨_,hb⟩ := forceWitness _ _ _ bad
    obtain ⟨_,hv⟩ := forceWitness _ _ _ hb
    exact Bool.noConfusion hv.1.2
  · obtain ⟨next,last,dec,_,hl,hr⟩ := more
    apply walkLeft f (P := P) (fun h => h.1.elim) (next.run false) _ _ _ x last hl
    · intro u aa hu
      exact outsideLeftDone G f u y _ y' _ aa last hy (next.transfer f false true) hu hr
    · intro p aa hp
      exact completeOutside13 G f hf y y' hy t next p aa last hp hr
termination_by z.rank
decreasing_by exact dec

-- Starting from Tree 2's shared 12/23 leaf, complete the whole outside
-- schedule. Tree 3's two root counts are chosen independently at its turn.
theorem fromOutsideSharedCut (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (x y x' y' : Script Tree) (a b c : ℕ) (hy : Plain y)
    (sx : Transfers f x x') (sy : Transfers f y y')
    (h₁ : PairTurn f (wins G false) true x y a) (h₂ : LeftWin f G false x' b)
    (h₃ : PairTurn f (wins G false) false y' tree c) : HasTriangle G := by
  let P := outsidePromise G f y
  have live := absorbOutsideRight G f x y x' tree a b (plainNoCuts _ hy) sx h₁ h₂
  apply walkLeft f (P := P) (fun h => h.1.elim) tree _ _ _ x' b live
  · intro u aa hu
    exact outsideLeftDone G f u y tree y' tree aa c sy (fun Q => (treeKeep f Q).mpr) hu h₃
  · intro p aa hp
    obtain ⟨r,hr⟩ := hp
    obtain ⟨t,ht⟩ := h₃
    let plan := List.replicate r HeaderReader.first ++ List.replicate t .second
    have hL : headerCount false plan = r := by simp [plan,headerCount,HeaderReader.reads]
    have hR : headerCount true plan = t := by simp [plan,headerCount,HeaderReader.reads]
    obtain ⟨zs,total,hs,sorted,h₄,h₅⟩ := synchronizeNodes f hf plan block block
      (PairTurn f P false p) (PairTurn f (wins G false) false y')
      (rightTurnBuilder f P (fun h => h.1.elim) _) (rightTurnBuilder f _ id _)
      aa c (max aa c) (hL ▸ hr) (hR ▸ ht)
    let base : NodeCursor (Word ℕ) Tree _ := NodeCursor.ofHeader zs total _ sorted
    let z := Exclusive.atRoot (side := false) (rest := List.replicate t .second) r (base.replan hs)
    have run (b : Bool) : z.run b = nodeBody block (headerIndices b zs) total := by
      change (NodeCursor.ofHeader zs total _ sorted).run b block done = _
      rw [NodeCursor.runOfHeader,bindDone]
    exact completeOutside13 G f hf y y' sy t z p total total (by rwa [run]) (by rwa [run])

end Erdos591Proof.HeightTwoGame
