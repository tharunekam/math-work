/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart7


namespace Erdos591Proof.HeightTwoGame

def CellEnds (s : List Event) := ∃ pre, ∃ x : ℕ, s = pre ++ [.builder x,.cut]

theorem prefixEnd {s : List Event} (h : CellEnds s) (p : List Event) : CellEnds (p ++ s) := by
  obtain ⟨pre,x,rfl⟩ := h
  exact ⟨p++pre,x,(List.append_assoc ..).symm⟩

theorem prefixRunEnds (p q r : List Event) (rs : List (List Event))
    (h : HasRunEnds (q :: r :: rs)) : HasRunEnds ((p++q) :: r :: rs) := by
  cases rs with
  | nil => trivial
  | cons z zs => exact ⟨prefixEnd h.1 p,h.2⟩

structure CellChain (ev : ℕ → List Event) (ts : List ℕ) : Prop where
  sorted : ts.Pairwise (· < ·)
  start : ∀ i ∈ ts, StartsClean (ev i)
  ends : ∀ i ∈ ts, ∀ j ∈ ts, i < j → CellEnds (ev i)

theorem CellChain.tail {ev : ℕ → List Event} {i : ℕ} {ts : List ℕ}
    (h : CellChain ev (i::ts)) : CellChain ev ts :=
  ⟨(List.pairwise_cons.mp h.sorted).2,fun j hj => h.start j (List.mem_cons_of_mem _ hj),
    fun j hj k hk => h.ends j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)⟩

theorem startsChain {ev : ℕ → List Event} {ts : List ℕ} (h : CellChain ev ts) :
    StartsClean (ts.flatMap ev) := by
  induction ts with
  | nil => intro u e; cases e
  | cons i ts ih => exact startsAppend (h.start i List.mem_cons_self) (ih h.tail)

structure RunMerge (ev : ℕ → List Event) (l r : List ℕ) where
  first : List Event
  second : List Event
  rest : List (List Event)
  times : List ℕ
  ordered : times.Pairwise (· < ·)
  member : ∀ i ∈ times, i ∈ l ∨ i ∈ r
  left : sideRuns (first::second::rest) = l.flatMap ev
  right : sideRuns (second::rest) = r.flatMap ev
  trace : (first::second::rest).flatten = times.flatMap ev
  starts : ∀ p ∈ first::second::rest, StartsClean p
  ends : HasRunEnds (first::second::rest)

theorem beforeTimes {ev : ℕ → List Event} {i j : ℕ} {l r : List ℕ}
    (hl : CellChain ev (i::l)) (hr : CellChain ev (j::r)) (hij : i < j)
    {n : ℕ} (hn : n ∈ l ∨ n ∈ j::r) : i < n := by
  rcases hn with h | h
  · exact (List.pairwise_cons.mp hl.sorted).1 n h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hij
    · exact hij.trans ((List.pairwise_cons.mp hr.sorted).1 _ h)

theorem mergeStages (ev : ℕ → List Event) (i j : ℕ) (l r : List ℕ)
    (hl : CellChain ev (i::l)) (hr : CellChain ev (j::r))
    (apart : ∀ n ∈ i::l, n ∉ j::r) (hij : i < j) :
    Nonempty (RunMerge ev (i::l) (j::r)) := by
  have hi := hl.start i List.mem_cons_self
  cases hls : l with
  | nil =>
    refine ⟨⟨ev i,(j::r).flatMap ev,[],i::j::r,
      List.pairwise_cons.mpr ⟨fun n hn => beforeTimes hl hr hij (.inr hn),hr.sorted⟩,
      ?_,by simp [sideRuns],rfl,by simp,?_,trivial⟩⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact .inl List.mem_cons_self
      · exact .inr hn
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hi
      · exact List.mem_singleton.mp hp ▸ startsChain hr
  | cons k ks =>
    rw [hls] at hl apart
    have hik := (List.pairwise_cons.mp hl.sorted).1 k List.mem_cons_self
    have dis (n : ℕ) (hn : n ∈ k::ks) := apart n (List.mem_cons_of_mem i hn)
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · obtain ⟨M⟩ := mergeStages ev k j ks r hl.tail hr dis hkj
      refine ⟨⟨ev i ++ M.first,M.second,M.rest,i::M.times,
        List.pairwise_cons.mpr ⟨fun n hn => beforeTimes hl hr hij (M.member n hn),M.ordered⟩,
        ?_,?_,M.right,?_,?_,prefixRunEnds _ _ _ _ M.ends⟩⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact .inl List.mem_cons_self
        · exact (M.member n hn).imp (List.mem_cons_of_mem _) id
      · change (ev i ++ M.first) ++ sideRuns M.rest = ev i ++ _
        rw [List.append_assoc]
        exact congrArg (ev i ++ ·) M.left
      · change (ev i ++ M.first) ++ (M.second :: M.rest).flatten = ev i ++ _
        rw [List.append_assoc]
        exact congrArg (ev i ++ ·) M.trace
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact startsAppend hi (M.starts _ List.mem_cons_self)
        · exact M.starts _ (List.mem_cons_of_mem _ hp)
    · exact (dis _ List.mem_cons_self List.mem_cons_self).elim
    · obtain ⟨M⟩ := mergeStages ev j k r ks hr hl.tail (fun n hn hn' => dis n hn' hn) hjk
      refine ⟨⟨ev i,M.first,M.second::M.rest,i::M.times,
        List.pairwise_cons.mpr ⟨fun n hn => beforeTimes hl hr hij (M.member n hn).symm,M.ordered⟩,
        ?_,?_,M.left,congrArg (ev i ++ ·) M.trace,?_,
        ⟨hl.ends _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) hik,M.ends⟩⟩⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact .inl List.mem_cons_self
        · exact (M.member n hn).symm.imp (List.mem_cons_of_mem _) id
      · exact congrArg (ev i ++ ·) M.right
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hi
        · exact M.starts _ hp
termination_by l.length + r.length
decreasing_by all_goals simp only [hls,List.length_cons]; omega

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

def slotTimes : ℕ → List ℕ
  | 0 => []
  | t+1 => slotTimes (Nat.unpair t).1 ++ [t]
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le _)

theorem memSlotTimes {i t : ℕ} (h : t ∈ slotTimes i) :
    t < i ∧ Relation.ReflTransGen SlotChild (t+1) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [slotTimes] at h
    | succ k =>
      rw [slotTimes,List.mem_append] at h
      obtain h | h := h
      · obtain ⟨hlt,ha⟩ := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le k)) h
        exact ⟨hlt.trans (Nat.lt_succ_of_le (Nat.unpair_left_le k)),ha.tail ⟨k,rfl,rfl⟩⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨Nat.lt_succ_self _,.refl⟩

theorem timesSorted (i : ℕ) : (slotTimes i).Pairwise (· < ·) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [slotTimes]
    | succ t =>
      rw [slotTimes,List.pairwise_append]
      exact ⟨ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t)),by simp,fun j hj k hk =>
        List.mem_singleton.mp hk ▸ (memSlotTimes hj).1.trans_le (Nat.unpair_left_le t)⟩

def firstStage : ℕ → ℕ
  | 0 => 0
  | t+1 => if (Nat.unpair t).1 = 0 then t else firstStage (Nat.unpair t).1
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le _)

theorem firstStageSpec {i : ℕ} (hi : i ≠ 0) :
    (Nat.unpair (firstStage i)).1 = 0 ∧ ∃ rest, slotTimes i = firstStage i :: rest := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => contradiction
    | succ t =>
      rw [firstStage,slotTimes]
      split
      next he => exact ⟨he,[],by rw [he,slotTimes]; rfl⟩
      next he =>
        obtain ⟨hp,rs,hr⟩ := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t)) he
        exact ⟨hp,rs++[t],by rw [hr]; rfl⟩

theorem sameFirstStage {i t : ℕ} (h : t ∈ slotTimes i) : firstStage (t+1) = firstStage i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [slotTimes] at h
    | succ k =>
      rw [slotTimes,List.mem_append] at h
      obtain h | h := h
      · have hp : (Nat.unpair k).1 ≠ 0 := by rintro e; simp [e,slotTimes] at h
        conv_rhs => rw [firstStage,if_neg hp]
        exact ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le k)) h
      · rw [List.mem_singleton.mp h]

theorem branchFromTimes (g : ℕ → ℕ) (i : ℕ) :
    branchTrace g Script.tree i = (slotTimes i).flatMap (fun t => (stageBatch g Script.tree t).events) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [branchTrace,slotTimes]
    | succ t =>
      rw [slotTimes,branchTrace,ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t))]
      simp

theorem stageFromRange (g : ℕ → ℕ) (i : ℕ) :
    stageTrace g Script.tree i = (List.range i).flatMap (fun t => (stageBatch g Script.tree t).events) := by
  induction i with
  | zero => rfl
  | succ t ih => simp [stageTrace,ih,List.range_succ]

theorem inheritFinal {A : Type} (g : ℕ → ℕ) (root : Script A) {i j : ℕ} {x : A}
    (h : Relation.ReflTransGen SlotChild i j) (hx : (stageTable g root i).slot i = .inl x) :
    (stageTable g root j).slot j = .inl x := by
  induction h with
  | refl => exact hx
  | tail h hc ih =>
    obtain ⟨t,rfl,rfl⟩ := hc
    rw [newSlot]
    simp only [stageBatch,StageTable.batch,(stableSlot g root (Nat.unpair_left_le t)).trans ih]

def afterBuilder (prev : Bool) : List Event → Prop
  | [] => True
  | .builder _ :: s => afterBuilder true s
  | .architect _ :: s => afterBuilder false s
  | .cut :: s => prev = true ∧ afterBuilder false s

theorem maskAfterBuilder {k : ℕ → Bool} {s t : List Event} (h : LeafMask k s t) (p : Bool) :
    afterBuilder p t := by
  induction h generalizing p with
  | nil => trivial
  | builder _ _ ih | dropBuilder _ _ ih => exact ih true
  | architect _ _ ih | dropArchitect _ _ ih => exact ih false
  | leaf _ _ ih => exact ⟨rfl,ih false⟩

theorem afterBuilderPrefix (p s : List Event) (b : Bool) (h : afterBuilder b (p++s)) :
    afterBuilder b p := by
  induction p generalizing b with
  | nil => trivial
  | cons e p ih =>
    cases e with
    | cut => exact ⟨h.1,ih _ h.2⟩
    | builder | architect => exact ih _ h

theorem afterCutTail (p s : List Event) (b : Bool) (h : afterBuilder b (p ++ .cut :: s)) :
    afterBuilder false s := by
  induction p generalizing b with
  | nil => exact h.2
  | cons e p ih =>
    cases e with
    | cut => exact ih _ h.2
    | builder | architect => exact ih _ h

theorem endAfterBuilder (p : List Event) (h : afterBuilder false (p ++ [.cut])) :
    CellEnds (p ++ [.cut]) := by
  cases p using List.reverseRecOn with
  | nil => exact Bool.noConfusion h.1
  | append_singleton pre e =>
    have aux (l : List Event) (b : Bool) (h : afterBuilder b (l ++ [e,.cut])) :
        ∃ n, e = .builder n := by
      induction l generalizing b with
      | nil =>
        cases e with
        | builder n => exact ⟨n,rfl⟩
        | architect => exact Bool.noConfusion h.1
        | cut => exact Bool.noConfusion h.2.1
      | cons a l ih =>
        cases a with
        | cut => exact ih _ h.2
        | builder | architect => exact ih _ h
    obtain ⟨x,rfl⟩ := aux pre false (by simpa only [List.append_assoc,List.singleton_append] using h)
    exact ⟨pre,x,List.append_assoc ..⟩

theorem minimalCellChain (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Tree)
    (hj : (stageTable g Script.tree j).slot j = .inl x)
    (minj : ∀ k < j, (stageTable g Script.tree k).slot k ≠ .inl x) :
    CellChain (fun t => (stageBatch g Script.tree t).events) (slotTimes j) := by
  have pending {i : ℕ} (hi : i < j) (ha : Relation.ReflTransGen SlotChild i j) :
      ∃ p, (stageTable g Script.tree i).slot i = .inr p := by
    cases he : (stageTable g Script.tree i).slot i with
    | inr p => exact ⟨p,rfl⟩
    | inl y =>
      have hy := Sum.inl.inj ((inheritFinal g Script.tree ha he).symm.trans hj)
      subst y
      exact (minj i hi he).elim
  have proper (t : ℕ) (ht : t ∈ slotTimes j) :
      afterBuilder false (stageBatch g Script.tree t).events := by
    obtain ⟨bs,_,hb,_⟩ := finalCanonicalDecoration g hg j x hj
    obtain ⟨_,_,_,hm⟩ := coarsenByLeafValue (fun _ => true) bs
    have hall := maskAfterBuilder hm false
    rw [hb] at hall
    obtain ⟨w,hw⟩ := finalPrefix g Script.tree (memSlotTimes ht).2
    rw [hw,branchTrace,List.append_assoc] at hall
    apply afterBuilderPrefix _ w false
    let i := (Nat.unpair t).1
    by_cases hi : i = 0
    · simpa only [show (Nat.unpair t).1 = 0 from hi,branchTrace,List.nil_append] using hall
    · obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hle : i ≤ t := Nat.unpair_left_le t
      have ha : SlotChild i (t+1) := ⟨t,rfl,rfl⟩
      obtain ⟨p,hp⟩ := pending (hle.trans_lt (memSlotTimes ht).1) ((memSlotTimes ht).2.head ha)
      rw [hu,newSlot] at hp
      have he := stageBatchEnd g Script.tree u
      rw [hp] at he
      obtain ⟨earlierMoves,he,_⟩ := he
      change afterBuilder false (branchTrace g Script.tree i ++ _) at hall
      rw [hu,branchTrace,he,List.append_assoc,List.append_assoc] at hall
      apply afterCutTail (branchTrace g Script.tree (Nat.unpair u).1 ++ earlierMoves) _ false
      simpa only [List.append_assoc,List.singleton_append] using hall
  refine ⟨timesSorted _,?_,?_⟩
  · intro t ht u he
    have hp := proper t ht
    rw [he] at hp
    exact Bool.noConfusion hp.1
  · intro t ht v hv htv
    have hlt : t+1 < j := (Nat.succ_le_of_lt htv).trans_lt (memSlotTimes hv).1
    obtain ⟨p,hp⟩ := pending hlt (memSlotTimes ht).2
    rw [newSlot] at hp
    have he := stageBatchEnd g Script.tree t
    rw [hp] at he
    obtain ⟨u,hu,_⟩ := he
    have h := proper t ht
    rw [hu] at h ⊢
    exact endAfterBuilder u h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem firstStageArity (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Tree)
    (hj : (stageTable g Script.tree j).slot j = .inl x) :
    let ev := (stageBatch g Script.tree (firstStage j)).events
    (readWordLabels true 0 ev).head? = some x.len ∧ x.len ∈ ev.filterMap Event.number := by
  have hne : j ≠ 0 := by rintro rfl; cases hj
  let t := firstStage j
  obtain ⟨hp,rs,hrs⟩ := firstStageSpec hne
  have heq : Nat.pair 0 (Nat.unpair t).2 = t := by simpa only [t,hp] using Nat.pair_unpair t
  obtain ⟨⟨u,hu⟩,_⟩ := initialStageBudget g hg (Nat.unpair t).2
  rw [heq,branchTrace,show (Nat.unpair t).1 = 0 from hp,branchTrace,List.nil_append] at hu
  let chunk := (stageBatch g Script.tree t).events
  have hcut : Event.cut ∈ chunk := by change _ ∈ (stageBatch g Script.tree t).events; rw [hu]; simp
  have hc : List.IsPrefix chunk (branchTrace g Script.tree j) := by
    rw [branchFromTimes,hrs]
    exact List.prefix_append _ _
  obtain ⟨bs,hx,hb,_⟩ := finalCanonicalDecoration g hg j x hj
  let m := activeBlocks 1 bs
  let header : List Event := .architect m.length :: m.map Event.builder ++ [.builder bs.length]
  have hhead : List.IsPrefix header (branchTrace g Script.tree j) := by
    rw [← hb]
    refine ⟨indexedMoves (fun _ b => b.moves) 1 bs,?_⟩
    simp [header,m,MarkedTree.moves,decorate,nodeMoves,List.append_assoc]
  have hnc : Event.cut ∉ header := by simp [header]
  obtain hh | hh := List.prefix_or_prefix_of_prefix hhead hc
  · obtain ⟨v,hv⟩ := hh
    change (readWordLabels true 0 chunk).head? = some x.len ∧ x.len ∈ chunk.filterMap Event.number
    rw [← hv,← hx]
    simp only [header,List.cons_append,List.append_assoc,readWordLabels,
      if_true,readIndexLabels,List.head?_cons,MarkedTree.word,decorate]
    simp [Event.number]
    exact ⟨.builder bs.length,Or.inr (Or.inl rfl),rfl⟩
  · exact (hnc (hh.sublist.subset hcut)).elim

theorem orderedRoots (g : ℕ → ℕ) (hg : StrictMono g) {i j : ℕ} {x y : Tree}
    (hx : (stageTable g Script.tree i).slot i = .inl x)
    (hy : (stageTable g Script.tree j).slot j = .inl y) (hxy : x.len < y.len) :
    firstStage i < firstStage j := by
  obtain ⟨ha,hm⟩ := firstStageArity g hg i x hx
  obtain ⟨hb,hn⟩ := firstStageArity g hg j y hy
  rcases lt_trichotomy (firstStage i) (firstStage j) with h | h | h
  · exact h
  · rw [h] at ha
    exact (hxy.ne (Option.some.inj (ha.symm.trans hb))).elim
  · have hs := (stageInterval g hg Script.tree hn).2
    have ht := (stageInterval g hg Script.tree hm).1
    exact (hxy.asymm ((hs.trans ((stageBoundMono g Script.tree).monotone h)).trans_lt ht)).elim

theorem Shrinks.ofRightSublist {s u v : List Event} (h : Shrinks s u) (hu : u.Sublist v) :
    Shrinks s v := by
  induction hu generalizing s with
  | slnil => exact h
  | cons e _ ih => exact .skip e (ih h)
  | cons_cons e _ ih =>
    cases h with
    | skip e h => exact .skip e (ih h)
    | cut h => exact .cut (ih h)
    | builder x h => exact .builder x (ih h)
    | architect hab h => exact .architect hab (ih h)

theorem stagePair (g : ℕ → ℕ) (hg : StrictMono g) {x y : Tree}
    (hx : x ∈ stagedWords g) (hy : y ∈ stagedWords g) (hxy : x.len < y.len) :
    ∃ (t u : MarkedTree) (s : List Event) (b : Bool), t.word = x ∧ u.word = y ∧
      t.consistent ∧ u.consistent ∧ Weave true t.moves u.moves s b ∧
      (0 :: s.filterMap Event.number).Pairwise (· < ·) ∧ Spaced g [] s := by
  classical
  let i := Nat.find hx
  let j := Nat.find hy
  have hi : (stageTable g Script.tree i).slot i = .inl x := Nat.find_spec hx
  have hj : (stageTable g Script.tree j).slot j = .inl y := Nat.find_spec hy
  have hl := minimalCellChain g hg i x hi (fun k hk => Nat.find_min hx hk)
  have hr := minimalCellChain g hg j y hj (fun k hk => Nat.find_min hy hk)
  have hab := orderedRoots g hg hi hj hxy
  have dis (n : ℕ) (hn : n ∈ slotTimes i) (hm : n ∈ slotTimes j) :=
    hab.ne ((sameFirstStage hn).symm.trans (sameFirstStage hm))
  obtain ⟨_,l,he⟩ := firstStageSpec (i := i) (by rintro e; rw [e] at hi; cases hi)
  obtain ⟨_,r,hf⟩ := firstStageSpec (i := j) (by rintro e; rw [e] at hj; cases hj)
  rw [he] at hl dis
  rw [hf] at hr dis
  let ev (t : ℕ) := (stageBatch g Script.tree t).events
  obtain ⟨M⟩ := mergeStages ev _ _ l r hl hr dis hab
  let rs := M.first :: M.second :: M.rest
  let cap := max i j
  have htime : M.times.Sublist (List.range cap) := by
    apply List.sublist_of_subperm_of_pairwise _ M.ordered List.pairwise_lt_range
    apply List.subperm_of_subset M.ordered.nodup
    intro n hn
    have ht := M.member n hn
    rw [← he,← hf] at ht
    exact List.mem_range.mpr (ht.elim (fun h => (memSlotTimes h).1.trans_le (le_max_left _ _))
      (fun h => (memSlotTimes h).1.trans_le (le_max_right _ _)))
  have htrace : rs.flatten.Sublist (stageTrace g Script.tree cap) := by
    rw [stageFromRange]
    change (M.first :: M.second :: M.rest).flatten.Sublist _
    rw [M.trace]
    exact htime.flatMap ev
  have sorted := stageTraceIncreasing g hg Script.tree cap [] (by simp)
  rw [List.append_nil] at sorted
  obtain ⟨keep,hkeep⟩ := chooseRunCuts rs M.ends
    ((List.pairwise_cons.mp sorted).2.sublist (shrinksNumbers (shrinksOfSublist htrace)))
  obtain ⟨bs,bx,bt,_⟩ := finalCanonicalDecoration g hg i x hi
  obtain ⟨cs,cy,ct,_⟩ := finalCanonicalDecoration g hg j y hj
  obtain ⟨t,tx,tc,tm⟩ := coarsenByLeafValue keep bs
  obtain ⟨u,uy,uc,um⟩ := coarsenByLeafValue keep cs
  rw [bt,branchFromTimes,he] at tm
  rw [ct,branchFromTimes,hf] at um
  have left : LeafMask keep t.moves (sideRuns rs) := by rw [show sideRuns rs = _ from M.left]; exact tm
  have right : LeafMask keep u.moves (sideRuns rs.tail) := by rw [show sideRuns rs.tail = _ from M.right]; exact um
  obtain ⟨s,b,hw,hs⟩ := weaveRunChoice keep rs hkeep M.starts left right
  have hwhole := hs.ofRightSublist htrace
  exact ⟨t,u,s,b,tx.trans bx,uy.trans cy,tc,uc,hw,spacedStageWeave g hg Script.tree cap hw hwhole⟩

theorem spacedFamilies (g : ℕ → ℕ) (hg : StrictMono g) : SpacedFamily g :=
  ⟨stagedWords g,stagedWordsOrderType g hg,fun _ hx _ hy h => stagePair g hg hx hy h⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Ordinal Script

universe w

theorem ramseyOfPositiveOpening
    (triangle : ∀ (G : SimpleGraph Tree) (f : ℕ → ℕ), StrictMono f →
      ∀ (d : ℕ) (b : Bool),
      ((increasing ((node (d+1) block).interleave tree) 0).score (wins G b)).outcome f true →
        ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :
    OrdinalCardinalRamsey ((ω : Ordinal.{w}) ^ ω ^ 2) (ω ^ ω ^ 2) 3 :=
  ramseyOfConstructions spacedFamilies triangle

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Filter Script

-- Fix the decorations in the local script of each vertex. Cut positions
-- may still depend on earlier Builder values. In an outside play, three
-- such scripts can share their Builder moves one round at a time.
def BuilderScript {A : Type} : Script A → Prop
  | .done _ => True
  | .builder t => ∀ n, BuilderScript (t n)
  | .cut p => BuilderScript p
  | .architect _ => False

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.PairGame
open Filter

theorem outcomeSubsequence (p : PairGame) (f h : ℕ → ℕ) (hh : StrictMono h)
    (b : Bool) (hp : p.outcome f b) : p.outcome (f ∘ h) b := by
  induction p with
  | terminal => exact hp
  | architect t ih =>
    cases b with
    | true => obtain ⟨i,hi⟩ := hp; exact ⟨i,ih _ hi⟩
    | false => exact fun i => ih i (hp i)
  | builder t ih =>
    obtain ⟨n,hn⟩ := eventually_atTop.mp hp
    exact eventually_atTop.mpr ⟨n,fun j hj => ih _ (hn _ (hj.trans (hh.id_le j)))⟩

theorem valueOfIdentityWin (p : PairGame) (h : p.outcome id true) : p.value := by
  induction p with
  | terminal => exact h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih _ hi⟩
  | builder t ih => exact Nat.hyperfilter_le_atTop (h.mono fun n hn => ih _ hn)

end Erdos591Proof.PairGame

namespace Erdos591Proof.LabelledGame

def recordHistory {A : Type} (t : LabelledGame A) (past : List ℕ) :
    LabelledGame (List ℕ × A) :=
  match t with
  | .terminal a => .terminal (past,a)
  | .builder q => .builder fun n => recordHistory (q n) (past ++ [n])
  | .architect q => .architect fun n => recordHistory (q n) (past ++ [n])

theorem scoreRecord {A : Type} (t : LabelledGame A) (past : List ℕ) (P : A → Prop) :
    ((recordHistory t past).score (fun z => P z.2)) = t.score P := by
  induction t generalizing past with
  | terminal => rfl
  | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n _)
  | builder t ih => exact congrArg PairGame.builder (funext fun n => ih n _)

-- A bounded statistic of the full history can be fixed before the next
-- Builder move. Other simultaneous winning games survive this thinning.
theorem predictFiniteHistory {A C : Type} [Finite C] (t : LabelledGame A)
    (P : A → Prop) (color : List ℕ → A → C) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, ((recordHistory t []).score
      (fun z => P z.2 ∧ color z.1 z.2 = c)).outcome (f ∘ g) true := by
  let q := recordHistory t []
  let cond (c : C) (z : List ℕ × A) := P z.2 ∧ color z.1 z.2 = c
  have he : (fun z => ∃ c, cond c z) = fun z : List ℕ × A => P z.2 := by
    funext z
    exact propext ⟨fun ⟨_,hp,_⟩ => hp,fun hp => ⟨_,hp,rfl⟩⟩
  have hw : ((q.reindex f).score (fun z => ∃ c, cond c z)).outcome id true := by
    apply (outcome_reindex q (fun z => ∃ c, cond c z) f id true).mpr
    rw [he,show q = recordHistory t [] from rfl,scoreRecord]
    exact h
  obtain ⟨c,hc⟩ := (valueFiniteUnion cond (q.reindex f)).mp (PairGame.valueOfIdentityWin _ hw)
  obtain ⟨g,hg,win,_⟩ := ((q.reindex f).score (cond c)).realize
  exact ⟨g,hg,c,(outcome_reindex q (cond c) f g true).mp (win hc)⟩

end Erdos591Proof.LabelledGame

namespace Erdos591Proof.LabelledGame

def mapLabel {A B : Type} (f : A → B) : LabelledGame A → LabelledGame B
  | .terminal a => .terminal (f a)
  | .architect t => .architect fun n => (t n).mapLabel f
  | .builder t => .builder fun n => (t n).mapLabel f

theorem scoreMapLabel {A B : Type} (t : LabelledGame A) (f : A → B) (P : B → Prop) :
    (t.mapLabel f).score P = t.score (P ∘ f) := by
  induction t with
  | terminal => rfl
  | architect t ih => exact congrArg PairGame.architect (funext ih)
  | builder t ih => exact congrArg PairGame.builder (funext ih)

theorem predictFiniteLabel {A C : Type} [Finite C] (t : LabelledGame A)
    (P : A → Prop) (color : A → C) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, (t.score (fun z => P z ∧ color z = c)).outcome (f ∘ g) true := by
  obtain ⟨g,hg,c,hc⟩ := predictFiniteHistory t P (fun _ z => color z) f h
  exact ⟨g,hg,c,by rwa [scoreRecord t [] (fun z => P z ∧ color z = c)] at hc⟩

end Erdos591Proof.LabelledGame
