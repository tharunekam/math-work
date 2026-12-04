/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart9


namespace Erdos591Proof.HeightTwoGame
open Script

def blockAt (ms : List ℕ) (i : ℕ) := block (decide (i ∈ ms))

def remainingBlocks (ms : List ℕ) (i n : ℕ) (k : Tuple (Word ℕ) (n+1) → Tree)
    (x : Word ℕ) : Script Tree :=
  (children (blockAt ms) n (i+1)).bind (fun xs => .done (k (toLex (x,xs))))

theorem readFirstBlock (ms : List ℕ) (i n : ℕ) (k : Tuple (Word ℕ) (n+1) → Tree) :
    (children (blockAt ms) (n+1) i).bind (fun xs => .done (k xs)) =
      (blockAt ms i).bind (remainingBlocks ms i n k) := by
  simp only [children,bindAssocScript,Script.bind]
  rfl

-- Both games start the first marked block after reading identical words
-- at all lower positions. The function k retains their common root prefix.
theorem enterSharedFirstBlock (f : ℕ → ℕ) (hf : StrictMono f) (G : SimpleGraph Tree)
    (ms ts : List ℕ) (mark : ℕ) (hm : mark ∈ ms) (ht : mark ∈ ts)
    (minM : ∀ j ∈ ms, mark ≤ j) (minT : ∀ j ∈ ts, mark ≤ j)
    (start len : ℕ) (lo : start ≤ mark) (hi : mark < start + len)
    (k : Tuple (Word ℕ) len → Tree) (a b : ℕ)
    (h₁ : LeftWin f G true ((children (blockAt ms) len start).bind (fun xs => .done (k xs))) a)
    (h₂ : LeftWin f G true ((children (blockAt ts) len start).bind (fun xs => .done (k xs))) b) :
    ∃ (n : ℕ) (assemble : Tuple (Word ℕ) (n+1) → Tree) (m r a' b' : ℕ),
      mark + n + 1 = start + len ∧
      LeftWin f G true ((node (m+1) leaf).bind (remainingBlocks ms mark n assemble)) a' ∧
      LeftWin f G true ((node (r+1) leaf).bind (remainingBlocks ts mark n assemble)) b' := by
  induction len generalizing start a b with
  | zero => omega
  | succ n ih =>
    rw [readFirstBlock] at h₁ h₂
    by_cases he : start = mark
    · subst start
      simp only [blockAt, hm, ht, decide_true] at h₁ h₂
      obtain ⟨m,hm'⟩ := h₁
      obtain ⟨r,hr'⟩ := h₂
      exact ⟨n,k,m,r,a,b,by omega,hm',hr'⟩
    · have hm' : start ∉ ms := fun hj => he (Nat.le_antisymm lo (minM _ hj))
      have ht' : start ∉ ts := fun hj => he (Nat.le_antisymm lo (minT _ hj))
      simp only [blockAt,hm',ht',decide_false] at h₁ h₂
      have hp : Plain (block false) := plainZeroNode _ (fun _ => trivial)
      obtain ⟨x,opt,_,hL,hR⟩ := synchronizePlain _ hf (block false) hp
        (remainingBlocks ms start n k) (remainingBlocks ts start n k)
        (LeftWin f G true) (LeftWin f G true) (leftWinStep _ _ _) (leftWinStep _ _ _)
        a b (max a b) h₁ h₂
      obtain ⟨v,p,m,r,a',b',hv,hl,hr⟩ := ih (start+1) (by omega) (by omega)
        (fun xs => k (toLex (x,xs))) (opt.getD a) (opt.getD b) hL hR
      exact ⟨v,p,m,r,a',b',by omega,hl,hr⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script


-- The first block count is learned after the root prefix. Only at that
-- position do we thin the sequence to predict the opponent's pivot.
theorem prepareInsideOpening (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (h : LeftWin f G true (node (d+1) block) 0) :
    (∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨
    ∃ (mark : ℕ) (rest : List (HeaderReader × ℕ)) (total n : ℕ)
      (assemble : Tuple (Word ℕ) (n+1) → Tree) (m r a b k : ℕ) (g : ℕ → ℕ)
      (pivot : Fin (k+1) × Fin (k+1)),
      let xs := (HeaderReader.both,mark) :: rest
      let p := (node (m+1) leaf).bind (remainingBlocks (headerIndices false xs) mark n assemble)
      let q := (node (r+1) leaf).bind (remainingBlocks (headerIndices true xs) mark n assemble)
      xs.map Prod.fst = openingLayout d true ∧
      (0 :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧ mark + n = total ∧
      k + 1 = m+1 - (if d = 0 then 1 else 0) ∧ StrictMono g ∧
      ((increasing ((markCounts p []).interleave (markCounts tree [])) a).score
        (fun z => wins G true (forgetCounts z) ∧ opponentPivot k z = pivot)).outcome (f ∘ g) true ∧
      LeftWin (f ∘ g) G true q b ∧ LeftWin (f ∘ g) G true (node (d+1) block) 0 := by
  obtain ⟨xs,total,layout,sorted,h₁,h₂⟩ := synchronizeOpeningRoots _ hf G d true h
  cases xs with
  | nil => cases layout
  | cons pair rest =>
    obtain ⟨reader,mark⟩ := pair
    have hreader : reader = .both := (List.cons.inj layout).1
    subst reader
    let xs := (HeaderReader.both,mark) :: rest
    have pos : 0 < mark := (List.pairwise_cons.mp sorted).1 _ List.mem_cons_self
    have higher := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1
    have bound : mark < total := higher _ (List.mem_append_right _ List.mem_cons_self)
    have mem (b : Bool) : mark ∈ headerIndices b xs := List.mem_cons_self
    have low (b : Bool) : ∀ j ∈ headerIndices b xs, mark ≤ j := by
      intro j hj
      change j ∈ mark :: headerIndices b rest at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
        exact (higher _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨v,(List.mem_filter.mp hv).1,rfl⟩))).le
    obtain ⟨n,assemble,m,r,a,b,hn,hL,hR⟩ := enterSharedFirstBlock _ hf G
      _ _ _ (mem false) (mem true) (low false) (low true) 1 total pos (by omega)
      (fun xs => ⟨total,xs⟩) total total h₁ h₂
    let c := m+1 - (if d = 0 then 1 else 0)
    by_cases hc : c = 0
    · left
      have hd : d = 0 := by by_contra hd; simp [c,hd] at hc
      subst d
      have hm : m = 0 := by simpa [c] using hc
      subst m
      have hem : rest = [] := by simpa [openingLayout] using (List.cons.inj layout).2
      subst rest
      refine oneCutWinsTriangle G f (show (game.score (wins G true)).outcome f true from ⟨1,h⟩) _ a ?_ hL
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
    · right
      obtain ⟨g,hg,pivot,hw⟩ := predictInsidePivot G f _ a (c-1) hL
      exact ⟨mark,rest,total,n,assemble,m,r,a,b,c-1,g,pivot,layout,sorted,by omega,by change c-1+1=c; omega,
        hg,hw,PairGame.outcomeSubsequence _ _ _ hg true hR,PairGame.outcomeSubsequence _ _ _ hg true h⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script


def insideLeafLayout (s c m r : ℕ) : List HeaderReader :=
  List.replicate s .first ++ [.both] ++ List.replicate (c-s-1) .first ++
    List.replicate r .second ++ List.replicate (m+1-c) .first

-- The layout uses the fixed pivot before any leaf index of either game
-- is drawn. The saved histories and both continuations are still live.
end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem clockedWitness {A : Type} (f : ℕ → ℕ) (P : Option A → Prop) (hb : ¬ P none)
    (t : LabelledGame (Option A)) (last : ℕ)
    (h : ((increasing t last).score P).outcome f true) :
    ∃ a s, P (some a) ∧ Follows t s (some a) ∧ (last :: s.filterMap Event.number).Pairwise (· < ·) := by
  induction t generalizing last with
  | terminal a =>
    cases a with
    | none => exact (hb h).elim
    | some a => exact ⟨a,[],h,.done _,by simp⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨a,s,ha,hs,hl⟩ := ih i last hi
    exact ⟨a,.architect i :: s,ha,.architect hs,hl⟩
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    change ((if last < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score
      P).outcome f true at hi
    split at hi
    next lt =>
      obtain ⟨a,s,ha,hs,hl⟩ := ih _ _ hi
      refine ⟨a,.builder (f i) :: s,ha,.builder hs,List.pairwise_cons.mpr ⟨?_,hl⟩⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lt
      · exact lt.trans ((List.pairwise_cons.mp hl).1 _ hv)
    next => exact (hb hi).elim

theorem readFinish {A B : Type} (p : Script A) (k : A → B)
    {s : List Event} {v : B} (h : Follows (p.finish (some ∘ k) none) s (some v)) :
    ∃ a, Reads p s a ∧ k a = v ∧ Event.cut ∉ s := by
  induction p generalizing s with
  | done x => cases h; exact ⟨_,.done _,rfl,by simp⟩
  | cut => cases h
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨a,ha,hv,hs⟩ := ih _ h
      exact ⟨a,.architect ha,hv,by simpa using hs⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨a,ha,hv,hs⟩ := ih _ h
      exact ⟨a,.builder ha,hv,by simpa using hs⟩

theorem readInterleave {A B : Type} (p : Script A) (q : Script B)
    {s : List Event} {x : A} {y : B} {b : Bool} (h : Follows (p.interleave q) s (some (x,y,b))) :
    ∃ l r, Reads p l x ∧ Reads q r y ∧ Weave true l r s b := by
  induction p generalizing q s with
  | done a =>
    obtain ⟨z,hz,he,hs⟩ := readFinish q (fun z => (a,z,false)) h
    cases he
    exact ⟨[],_,.done _,hz,.finishLeft hs⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih _ q h
      exact ⟨_,_,.architect hl,hr,.leftMove (by simp) hw⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih _ q h
      exact ⟨_,_,.builder hl,hr,.leftMove (by simp) hw⟩
  | cut p ih =>
    suffices aux : ∃ l r, Reads p l x ∧ Reads q r y ∧ Weave false l r s b by
      obtain ⟨l,r,hl,hr,hw⟩ := aux
      exact ⟨_,r,.cut hl,hr,.leftCut hw⟩
    induction q generalizing s with
    | done a =>
      obtain ⟨z,hz,he,hs⟩ := readFinish p (fun z => (z,a,true)) h
      cases he
      exact ⟨_,[],hz,.done _,.finishRight hs⟩
    | cut q =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih q h
      exact ⟨l,_,hl,.cut hr,.rightCut hw⟩
    | architect t iq =>
      cases h with
      | architect h =>
        obtain ⟨l,r,hl,hr,hw⟩ := iq _ h
        exact ⟨l,_,hl,.architect hr,.rightMove (by simp) hw⟩
    | builder t iq =>
      cases h with
      | builder h =>
        obtain ⟨l,r,hl,hr,hw⟩ := iq _ h
        exact ⟨l,_,hl,.builder hr,.rightMove (by simp) hw⟩

-- An isolated completion of any live pair position exposes the actual
-- two scripts, their interleaving, and the increasing numerical history.
theorem completePairPosition {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (p : Script A) (q : Script B) (last : ℕ)
    (h : ((increasing (p.interleave q) last).score P).outcome f true) :
    ∃ x y b l r s, P (some (x,y,b)) ∧ Reads p l x ∧ Reads q r y ∧ Weave true l r s b ∧
      (last :: s.filterMap Event.number).Pairwise (· < ·) := by
  obtain ⟨⟨x,y,b⟩,s,hv,hs,ht⟩ := clockedWitness f P hb _ last h
  obtain ⟨l,r,hl,hr,hw⟩ := readInterleave p q hs
  exact ⟨x,y,b,l,r,s,hv,hl,hr,hw,ht⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

def Event.architectNumber : Event → Option ℕ
  | .architect n => some n
  | _ => none

theorem readCountHistory {A : Type} (p : Script A) (past : List ℕ)
    {s ns x} (h : Reads (markCounts p past) s (ns,x)) :
    Reads p s x ∧ ns = past ++ s.filterMap Event.architectNumber := by
  induction p generalizing past s with
  | done a =>
    cases h
    exact ⟨.done _,by simp⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨hp,he⟩ := ih past h
      exact ⟨.cut hp,he⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨hp,he⟩ := ih _ _ h
      exact ⟨.architect hp,by simpa [Event.architectNumber,List.append_assoc] using he⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨hp,he⟩ := ih _ _ h
      exact ⟨.builder hp,he⟩

theorem Weave.localNumbers {c b : Bool} {l r s : List Event} (h : Weave c l r s b) :
    (l.filterMap Event.number).Sublist (s.filterMap Event.number) ∧
    (r.filterMap Event.number).Sublist (s.filterMap Event.number) := by
  induction h with
  | finishLeft => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | finishRight => exact ⟨List.Sublist.refl _,List.nil_sublist _⟩
  | @leftMove e _ _ _ _ _ _ ih =>
    cases e with
    | builder n => exact ⟨ih.1.cons_cons n,ih.2.cons n⟩
    | cut | architect => exact ih
  | @rightMove e _ _ _ _ _ _ ih =>
    cases e with
    | builder n => exact ⟨ih.1.cons n,ih.2.cons_cons n⟩
    | cut | architect => exact ih
  | leftCut _ ih | rightCut _ ih => exact ih


-- A completed increasing play has exactly one positive group of leaf
-- cuts per marked block. Its first Architect choice is their group count.

theorem treeControlShape {s : List Event} {x : Tree} (h : Reads tree s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ds : List ℕ, (∀ n ∈ ds, 0 < n) ∧
      s.filter control = .architect ds.length ::
        ds.flatMap (fun n => .architect (n-1) :: List.replicate n .cut) := by
  obtain ⟨t,hc,rfl,_⟩ := decorationOfRead h
  have he := markedTreeCanonical t hc hs
  let bs := t.blocks
  rw [MarkedTree.builderMoves] at hs
  have hb : (0 :: bs.flatMap MarkedBlock.numbers).Pairwise (· < ·) :=
    hs.sublist (((List.Sublist.refl _).cons bs.length).trans
      (List.sublist_append_right _ _) |>.cons_cons 0)
  refine ⟨degrees bs,positiveDegrees bs,?_⟩
  calc
    _ = (decorate bs).moves.filter control := congrArg (fun w : MarkedTree => w.moves.filter control) he.symm
    _ = _ := by
      have ha (v : ℕ) : (control : Event → Bool) (.architect v) = true := rfl
      simp [MarkedTree.moves,decorate,ha,controlNode,controlBlocks bs 1 hb,degreesLength 1 bs]

theorem shapeNumbers (s : List Event) :
    (s.filter control).filterMap Event.architectNumber = s.filterMap Event.architectNumber ∧
      (s.filter control).count .cut = s.count .cut := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e s ih =>
    have ha (v : ℕ) : (control : Event → Bool) (.architect v) = true := rfl
    have hb (v : ℕ) : (control : Event → Bool) (.builder v) = false := rfl
    have hc : (control : Event → Bool) .cut = true := rfl
    cases e <;> simp [ha,hb,hc,Event.architectNumber,List.filterMap_cons,ih.1,ih.2]

theorem shapeGroups (ds : List ℕ) :
    let groups := ds.flatMap (fun n => Event.architect (n-1) :: List.replicate n .cut)
    groups.filterMap Event.architectNumber = ds.map (·-1) ∧ groups.count .cut = ds.sum := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ds ih =>
    simpa [List.flatMap_cons,List.filterMap_append,Event.architectNumber,List.count_cons,
      List.filterMap_replicate,List.count_replicate,List.count_append,Nat.add_comm] using ih

theorem recordedTreeCuts {s : List Event} {x : Tree} {ns : List ℕ}
    (h : Reads (markCounts tree []) s (ns,x)) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ds : List ℕ, ns = ds.length :: ds ∧ s.count .cut = (ds.map (·+1)).sum := by
  obtain ⟨hr,hn⟩ := readCountHistory tree [] h
  obtain ⟨ds,hpos,hd⟩ := treeControlShape hr hs
  obtain ⟨ha,hc⟩ := shapeNumbers s
  rw [hd] at ha hc
  obtain ⟨hs₁,hs₂⟩ := shapeGroups ds
  have he : (ds.map (·-1)).map (·+1) = ds := by
    rw [List.map_map]
    calc
      _ = ds.map id := by
        apply List.map_congr_left
        intro x hx
        have := hpos x hx
        change x-1+1 = x
        omega
      _ = ds := List.map_id _
  refine ⟨ds.map (·-1),?_,?_⟩
  · simpa [hn,Event.architectNumber,hs₁] using ha.symm
  · simpa [he,hs₂,List.count_cons] using hc.symm

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem readFirstLeafCount (m : ℕ) {s : List Event} {x : Word ℕ}
    (h : Reads (node (m+1) leaf) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    s.count .cut = m+1 := by
  have hr : Reads (block (decide (0 ∈ [0]))) (.architect m :: s) x := .architect h
  obtain ⟨b,hb,he,_⟩ := blockOfRead [0] 0 _ _ hr
  have ne := hb.mp List.mem_cons_self
  have sorted : (0 :: b.numbers).Pairwise (· < ·) := by
    rw [← b.builderMoves,← he]
    exact hs
  have ht := controlBlock b sorted
  rw [if_neg ne,← he] at ht
  have ha : (control : Event → Bool) (.architect m) = true := rfl
  simp only [List.filter_cons,ha,ite_true] at ht
  have eq := Event.architect.inj (List.cons.inj ht).1
  have count := congrArg (List.count Event.cut) (List.cons.inj ht).2
  rw [(shapeNumbers s).2,List.count_replicate_self] at count
  have := List.length_pos_iff.mpr ne
  omega

theorem separateSorted (u v : List Event)
    (h : (0 :: (u++v).filterMap Event.number).Pairwise (· < ·)) :
    (0 :: u.filterMap Event.number).Pairwise (· < ·) ∧
    (0 :: v.filterMap Event.number).Pairwise (· < ·) := by
  rw [List.filterMap_append] at h
  exact ⟨h.sublist ((List.sublist_append_left _ _).cons_cons 0),
    h.sublist ((List.sublist_append_right _ _).cons_cons 0)⟩

theorem laterBlockCut (ms : List ℕ) (j : ℕ) (hj : j ∈ ms) (n i : ℕ)
    (lo : i ≤ j) (hi : j < i+n) {s x}
    (h : Reads (children (blockAt ms) n i) s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) : 0 < s.count Event.cut := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    obtain ⟨b,u,v,hu,hv,rfl⟩ := splitRead (blockAt ms i) _ h
    obtain ⟨su,sv⟩ := separateSorted _ _ hs
    rw [List.count_append]
    by_cases he : i = j
    · subst i
      change Reads (block (decide (j ∈ ms))) u b at hu
      simp only [hj,decide_true,block,if_true] at hu
      cases hu with
      | @architect _ m w _ hw =>
        have ct := readFirstLeafCount m hw su
        have hcount : (Event.architect m :: w).count .cut = w.count .cut := by simp
        omega
    · obtain ⟨xs,w,z,hw,hz,rfl⟩ := splitRead (children (blockAt ms) n (i+1)) _ hv
      cases hz
      obtain ⟨sw,_⟩ := separateSorted _ _ sv
      have := ih (i+1) (by omega) (by omega) hw sw
      simp only [List.append_nil]
      omega

theorem Weave.cutBalance {first b : Bool} {l r s : List Event} (w : Weave first l r s b) :
    l.count .cut + (!first).toNat = r.count .cut + b.toNat := by
  induction w with
  | finishLeft h | finishRight h => simp [List.count_eq_zero_of_not_mem h]
  | leftMove h _ ih | rightMove h _ ih => simpa [List.count_cons,h] using ih
  | leftCut _ ih | rightCut _ ih => simp_all [Bool.toNat] <;> omega

-- The checked count lower bound turns the bounded prediction into the
-- index of an actual marked block in every permissible right completion.
theorem predictedBlockExists {s : List Event} {y : Tree} {ns : List ℕ} {k : ℕ}
    (h : Reads (markCounts tree []) s (ns,y)) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·))
    (hk : k < s.count .cut) :
    ∃ n pre m tail, ns = n :: (pre ++ m :: tail) ∧
      cutPivot k ns.tail = (pre.length,(pre.map (·+1)).sum) ∧ pre.length < n ∧
      (pre.map (·+1)).sum ≤ k ∧ k < (pre.map (·+1)).sum + (m+1) := by
  obtain ⟨ds,rfl,he⟩ := recordedTreeCuts h hs
  obtain ⟨pre,m,tail,hds,hp,hl,hu⟩ := cutPivotSpec ds k (he ▸ hk)
  exact ⟨ds.length,pre,m,tail,by rw [← hds],hp,by simp [hds],hl,hu⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

theorem firstResidualCuts (m : ℕ) (ms : List ℕ) (mark n : ℕ)
    (k : Tuple (Word ℕ) (n+1) → Tree) {s x}
    (h : Reads ((node (m+1) leaf).bind (remainingBlocks ms mark n k)) s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    m+1 ≤ s.count Event.cut ∧
    ((∃ j ∈ ms, mark < j ∧ j ≤ mark+n) → m+2 ≤ s.count Event.cut) := by
  obtain ⟨b,u,v,hu,hv,rfl⟩ := splitRead (node (m+1) leaf) _ h
  obtain ⟨su,sv⟩ := separateSorted _ _ hs
  have ct := readFirstLeafCount m hu su
  rw [List.count_append,ct]
  refine ⟨by omega,?_⟩
  rintro ⟨j,hj,lo,hi⟩
  obtain ⟨tail,w,z,hw,hz,rfl⟩ := splitRead (children (blockAt ms) n (mark+1)) _ hv
  cases hz
  have := laterBlockCut _ _ hj _ _ (by omega) (by omega) hw (separateSorted _ _ sv).1
  simp only [List.append_nil]
  omega

theorem headerIndicesLength (b : Bool) (xs : List (HeaderReader × ℕ)) :
    (headerIndices b xs).length = headerCount b (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : x.1.reads b <;> simpa [headerIndices,headerCount,he] using ih

-- For the root layout actually allocated in the inside opening, every
-- increasing completion puts the predicted cut inside the stated block.
theorem insidePivotInReply (d mark n m k : ℕ) (rest : List (HeaderReader × ℕ))
    (assemble : Tuple (Word ℕ) (n+1) → Tree)
    (layout : ((HeaderReader.both,mark) :: rest).map Prod.fst = openingLayout d true)
    (ordered : (0 :: (mark :: (rest.map Prod.snd ++ [mark+n]))).Pairwise (· < ·))
    (hk : k+1 = m+1 - (if d=0 then 1 else 0))
    {l r s : List Event} {ns ds : List ℕ} {x y : Tree} {last : ℕ}
    (hl : Reads (markCounts ((node (m+1) leaf).bind (remainingBlocks
      (headerIndices false ((HeaderReader.both,mark)::rest)) mark n assemble)) []) l (ns,x))
    (hr : Reads (markCounts tree []) r (ds,y))
    (hw : Weave true l r s true) (hs : (last :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ count pre e tail, ds = count :: (pre ++ e :: tail) ∧
      cutPivot k ds.tail = (pre.length,(pre.map (·+1)).sum) ∧ pre.length < count ∧
      (pre.map (·+1)).sum ≤ k ∧ k < (pre.map (·+1)).sum + (e+1) := by
  have hzero : (0 :: s.filterMap Event.number).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun j hj => (Nat.zero_le last).trans_lt ((List.pairwise_cons.mp hs).1 j hj),
      (List.pairwise_cons.mp hs).2⟩
  obtain ⟨hmin,hextra⟩ := firstResidualCuts _ _ _ _ _ (readCountHistory _ [] hl).1
    (hzero.sublist (hw.localNumbers.1.cons_cons 0))
  have hbal := hw.cutBalance
  change l.count .cut + 0 = r.count .cut + 1 at hbal
  apply predictedBlockExists hr (hzero.sublist (hw.localNumbers.2.cons_cons 0))
  by_cases hd : d=0
  · simp only [if_pos hd] at hk
    omega
  · simp only [if_neg hd,Nat.sub_zero] at hk
    have hlen := headerIndicesLength false ((HeaderReader.both,mark)::rest)
    rw [layout] at hlen
    change (mark :: headerIndices false rest).length = _ at hlen
    simp [headerCount,openingLayout,HeaderReader.reads] at hlen
    have hne : headerIndices false rest ≠ [] := by
      intro hem
      simp [hem] at hlen
      omega
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    have hm : v.2 ∈ rest.map Prod.snd := List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,rfl⟩
    have lower := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 _ (List.mem_append_left _ hm)
    have upper := (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).2).2.2
      _ hm _ List.mem_cons_self
    have := hextra ⟨v.2,List.mem_cons_of_mem _ hj,lower,upper.le⟩
    omega

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- The same tuple constructor is carried through both games. Their outer
-- continuations may differ, even in the types of values they return.
def childRun {A V B : Type} (child : ℕ → Script A) (n i : ℕ)
    (assemble : Tuple A n → V) (resume : V → Script B) : Script B :=
  (children child n i).bind fun xs => resume (assemble xs)

theorem childRunSucc {A V B : Type} (child : ℕ → Script A) (n i : ℕ)
    (assemble : Tuple A (n+1) → V) (resume : V → Script B) :
    childRun child (n+1) i assemble resume =
      (child i).bind fun x => childRun child n (i+1)
        (fun xs => assemble (toLex (x,xs))) resume := by
  simp only [childRun,children,bindAssocScript,Script.bind]

def BuilderStep {A : Type} (f : ℕ → ℕ) (L : Script A → ℕ → Prop) : Prop :=
  ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i)

-- Fill the actual children preceding the next mark, including any gaps
-- created by thinning f. Both residuals receive the very same prefix.
theorem playChildPrefix {A V B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (hL : BuilderStep f L) (hR : BuilderStep f R)
    (p q : ℕ → Script A) (n i mark : ℕ) (lo : i ≤ mark) (hi : mark ≤ i+n)
    (plain : ∀ j, i ≤ j → j < mark → Plain (p j) ∧ p j = q j)
    (assemble : Tuple A n → V) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (childRun p n i assemble u) a)
    (hr : R (childRun q n i assemble v) b) :
    ∃ (m : ℕ) (put : Tuple A m → V) (last : Option ℕ),
      mark + m = i+n ∧ (∀ z ∈ last, floor < z) ∧
      L (childRun p m mark put u) (last.getD a) ∧
      R (childRun q m mark put v) (last.getD b) := by
  induction n generalizing i a b floor with
  | zero =>
    have he : mark = i := by omega
    subst mark
    exact ⟨0,assemble,none,rfl,by simp,hl,hr⟩
  | succ n ih =>
    by_cases he : i = mark
    · subst mark
      exact ⟨n+1,assemble,none,rfl,by simp,hl,hr⟩
    obtain ⟨hp,eq⟩ := plain i le_rfl (by omega)
    rw [childRunSucc] at hl hr
    rw [← eq] at hr
    obtain ⟨x,opt,hs,h₁,h₂⟩ := synchronizePlain f hf (p i) hp _ _ L R hL hR a b floor hl hr
    obtain ⟨m,put,next,hm,hs',h₃,h₄⟩ := ih (i+1) (by omega) (by omega)
      (fun j hj => plain j (by omega)) (fun xs => assemble (toLex (x,xs)))
      (opt.getD a) (opt.getD b) (opt.getD floor) h₁ h₂
    refine ⟨m,put,next.or opt,by omega,?_,?_,?_⟩
    · cases next with
      | none => exact hs
      | some z =>
        have H := hs' z rfl
        cases opt with
        | none => simpa using H
        | some t => simpa using Nat.lt_trans (hs t rfl) H
    · cases next <;> exact h₃
    · cases next <;> exact h₄

def leafRun (ms : List ℕ) (i : ℕ) := leaf (decide (i ∈ ms))

def cutIf {A : Type} (marked : Bool) (p : Script A) : Script A :=
  if marked then .cut p else p

-- At the selected leaf a common value is issued once. A reader that
-- marked this index sees a cut immediately; the other can stay in place.
theorem playSharedLeaf {V B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (hL : BuilderStep f L) (hR : BuilderStep f R)
    (ms ts : List ℕ) (i n : ℕ) (assemble : Tuple ℕ (n+1) → V)
    (u : V → Script B) (v : V → Script C) (a b floor : ℕ)
    (hl : L (childRun (leafRun ms) (n+1) i assemble u) a)
    (hr : R (childRun (leafRun ts) (n+1) i assemble v) b) :
    ∃ x, floor < x ∧
      L (cutIf (decide (i ∈ ms)) (childRun (leafRun ms) n (i+1)
        (fun xs => assemble (toLex (x,xs))) u)) x ∧
      R (cutIf (decide (i ∈ ts)) (childRun (leafRun ts) n (i+1)
        (fun xs => assemble (toLex (x,xs))) v)) x := by
  rw [childRunSucc] at hl hr
  have fresh : ∀ᶠ k in atTop, floor < f k :=
    (eventually_gt_atTop floor).mono fun k hk => hk.trans_le (hf.id_le k)
  obtain ⟨k,hk,hp,hq⟩ := (fresh.and ((hL _ _ hl).and (hR _ _ hr))).exists
  refine ⟨f k,hk,?_,?_⟩
  · by_cases h : i ∈ ms <;> simpa [leafRun,leaf,h,Script.bind,cutIf] using hp
  · by_cases h : i ∈ ts <;> simpa [leafRun,leaf,h,Script.bind,cutIf] using hq

end Erdos591Proof.HeightTwoGame
