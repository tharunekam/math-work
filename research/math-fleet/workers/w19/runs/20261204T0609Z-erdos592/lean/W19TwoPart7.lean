/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart6


namespace Erdos591Proof.HeightTwoGame

def ProperSwitches : List Event → Prop
  | [] => True
  | .cut :: s => (∃ n u, s = .builder n :: u) ∧ ProperSwitches s
  | _ :: s => ProperSwitches s

theorem switchesAppend (s t : List Event) (hs : ProperSwitches s) (ht : ProperSwitches t) :
    ProperSwitches (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons e s ih =>
    cases e with
    | builder | architect => exact ih hs
    | cut =>
      obtain ⟨⟨n,u,hu⟩,hr⟩ := hs
      exact ⟨⟨n,u++t,by rw [hu]; rfl⟩,ih hr⟩

theorem switchesNode (m : List ℕ) (n : ℕ) (s : List Event) (hs : ProperSwitches s) :
    ProperSwitches (nodeMoves m n s) := by
  induction m with
  | nil => exact hs
  | cons _ _ ih => exact ih

theorem switchesLeaves (m : List ℕ) (i : ℕ) (xs : List ℕ)
    (h : ∀ j ∈ m, j+1 < i+xs.length) : ProperSwitches (indexedMoves (leafMoves m) i xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    have ht := ih (i+1) (fun j hj => by have := h j hj; simp only [List.length_cons] at this; omega)
    by_cases hm : i ∈ m
    · have hn : xs ≠ [] := by rintro rfl; have := h i hm; simp at this
      obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil hn
      simp only [indexedMoves,leafMoves,if_pos hm,List.cons_append,List.nil_append,ProperSwitches]
      exact ⟨⟨y,_,rfl⟩,ht⟩
    · simpa only [indexedMoves,leafMoves,if_neg hm,List.cons_append,List.nil_append,
        ProperSwitches] using ht

theorem switchesBlock (b : MarkedBlock) (hs : b.numbers.Pairwise (· < ·)) :
    ProperSwitches b.moves := by
  have hp := (List.pairwise_append.mp hs).2.2
  have hu (j : ℕ) (hj : j ∈ b.marked) : j + 1 < 1+b.leaves.length := by
    have := hp j hj b.leaves.length List.mem_cons_self
    omega
  have hn := switchesNode b.marked b.leaves.length _ (switchesLeaves b.marked 1 b.leaves hu)
  dsimp only [MarkedBlock.moves]
  split <;> exact hn

theorem switchesBlocks (bs : List MarkedBlock) (i : ℕ)
    (hs : (bs.flatMap MarkedBlock.numbers).Pairwise (· < ·)) :
    ProperSwitches (indexedMoves (fun _ b => b.moves) i bs) := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hb,hbs,_⟩ := List.pairwise_append.mp hs
    exact switchesAppend _ _ (switchesBlock b hb) (ih _ hbs)

theorem nextLeafAfterSwitch {t : MarkedTree} {p s : List Event}
    (he : t.moves = p ++ .cut :: s) (hs : t.numbers.Pairwise (· < ·)) :
    ∃ n u, s = .builder n :: u := by
  have hb := ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).2)
  have h : ProperSwitches t.moves :=
    switchesNode t.marked t.blocks.length _ (switchesBlocks _ 1 hb)
  rw [he] at h
  clear he
  induction p with
  | nil => exact h.1
  | cons e p ih =>
    cases e with
    | cut => exact ih h.2
    | builder | architect => exact ih h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem batchInterval {A : Type} (g : ℕ → ℕ) (hg : StrictMono g)
    (r : ℕ) (p : Script A) (n : ℕ) (v : ℕ)
    (hv : v ∈ (nextBatch g r p n).events.filterMap Event.number) :
    n < v ∧ v ≤ (nextBatch g r p n).bound := by
  induction p generalizing n with
  | done => cases hv
  | cut p ih => cases hv
  | architect t ih =>
    obtain ⟨hl,hu⟩ := ih r (advance n r) hv
    exact ⟨((Nat.le_succ n).trans (le_max_left _ _)).trans_lt hl,hu⟩
  | builder t ih =>
    let a := g (n+1)
    change v ∈ a :: (nextBatch g r (t a) (advance n a)).events.filterMap Event.number at hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact ⟨hg.id_le _,(le_max_right _ _).trans (nextBound g r (t a) _)⟩
    · obtain ⟨hl,hu⟩ := ih a (advance n a) h
      exact ⟨((Nat.le_succ n).trans (le_max_left _ _)).trans_lt hl,hu⟩

theorem stageInterval {A : Type} (g : ℕ → ℕ) (hg : StrictMono g) (root : Script A)
    {v t : ℕ} (hv : v ∈ (stageBatch g root t).events.filterMap Event.number) :
    (stageTable g root t).bound < v ∧ v ≤ (stageTable g root (t+1)).bound := by
  change _ ∧ v ≤ ((stageTable g root t).batch g t).bound
  change v ∈ ((stageTable g root t).batch g t).events.filterMap Event.number at hv
  unfold StageTable.batch at *
  split at hv
  · cases hv
  · obtain ⟨hl,hu⟩ := batchInterval g hg _ _ _ _ hv
    exact ⟨(Nat.le_succ _).trans_lt hl,hu⟩

theorem batchEnd {A : Type} (g : ℕ → ℕ) (r : ℕ) (p : Script A) (n : ℕ) :
    match (nextBatch g r p n).result with
    | .inl _ => Event.cut ∉ (nextBatch g r p n).events
    | .inr _ => ∃ u, (nextBatch g r p n).events = u ++ [.cut] ∧ Event.cut ∉ u := by
  induction p generalizing n with
  | done => exact List.not_mem_nil
  | cut => exact ⟨[],rfl,List.not_mem_nil⟩
  | architect t ih =>
    specialize ih r (advance n r)
    dsimp only [nextBatch]
    split at *
    · simpa using ih
    · obtain ⟨u,hu,hn⟩ := ih
      exact ⟨.architect r :: u,congrArg _ hu,by simpa using hn⟩
  | builder t ih =>
    specialize ih (g (n+1)) (advance n (g (n+1)))
    dsimp only [nextBatch]
    split at *
    · simpa using ih
    · obtain ⟨u,hu,hn⟩ := ih
      exact ⟨.builder _ :: u,congrArg _ hu,by simpa using hn⟩

theorem stageBatchEnd {A : Type} (g : ℕ → ℕ) (root : Script A) (t : ℕ) :
    match (stageBatch g root t).result with
    | .inl _ => Event.cut ∉ (stageBatch g root t).events
    | .inr _ => ∃ u, (stageBatch g root t).events = u ++ [.cut] ∧ Event.cut ∉ u := by
  unfold stageBatch StageTable.batch
  cases (stageTable g root t).slot (Nat.unpair t).1 with
  | inl x => exact List.not_mem_nil
  | inr p => exact batchEnd .. 

theorem emptyBatch {A : Type} (g : ℕ → ℕ) (rank : ℕ) (p : Script A) (bound : ℕ)
    (he : (nextBatch g rank p bound).events = []) :
    ∃ x, (nextBatch g rank p bound).result = .inl x := by
  cases p with
  | done x => exact ⟨x,rfl⟩
  | builder | architect | cut => cases he

theorem finalPrefix {A : Type} (g : ℕ → ℕ) (root : Script A) {i j : ℕ}
    (h : Relation.ReflTransGen SlotChild i j) :
    ∃ u, branchTrace g root j = branchTrace g root i ++ u := by
  rcases h.cases_tail with rfl | ⟨a,ha,hab⟩
  · exact ⟨[],by simp⟩
  · exact branchExtends g root (Relation.TransGen.tail' ha hab)

def stageCone (g : ℕ → ℕ) (i : ℕ) : Set Tree :=
  {x | ∃ j, Relation.ReflTransGen SlotChild i j ∧ (stageTable g Script.tree j).slot j = .inl x}

theorem orderedStageChildren (g : ℕ → ℕ) (hg : StrictMono g) (i : ℕ) (u : List Event)
    (hu : branchTrace g Script.tree i = u ++ [.cut]) {t v : ℕ} (htv : t < v)
    (ht : (Nat.unpair t).1 = i) (hv : (Nat.unpair v).1 = i)
    {x y : Tree} (hx : x ∈ stageCone g (t+1)) (hy : y ∈ stageCone g (v+1)) : x < y := by
  have first (a : ℕ) (ha : (Nat.unpair a).1 = i) (z : Tree) (hz : z ∈ stageCone g (a+1)) :
      ∃ n s, n ∈ (stageBatch g Script.tree a).events.filterMap Event.number ∧
        Reads Script.tree (u ++ .cut :: .builder n :: s) z := by
    obtain ⟨j,hd,hj⟩ := hz
    obtain ⟨w,hw⟩ := finalPrefix g Script.tree hd
    rw [branchTrace,ha,hu,List.append_assoc,List.append_assoc] at hw
    obtain ⟨bs,hword,htrace,_⟩ := finalCanonicalDecoration g hg j z hj
    have hsort := stageTraceIncreasing g hg Script.tree j [] (by simp)
    rw [List.append_nil] at hsort
    have hnums := (List.pairwise_cons.mp (hsort.sublist ((shrinksNumbers
      (shrinksOfSublist (branchTraceSublist g Script.tree j))).cons_cons 0))).2
    rw [← htrace,MarkedTree.builderMoves] at hnums
    obtain ⟨n,s,he⟩ := nextLeafAfterSwitch (htrace.trans hw) hnums
    have hne : (stageBatch g Script.tree a).events ≠ [] := by
      intro hnil
      have hz' : ∃ q, (stageBatch g Script.tree a).result = .inl q := by
        unfold stageBatch StageTable.batch at hnil ⊢
        split at hnil
        · exact ⟨_,rfl⟩
        · exact emptyBatch _ _ _ _ hnil
      obtain ⟨q,hq⟩ := hz'
      obtain ⟨bs',_,he',_⟩ := finalCanonicalDecoration g hg (a+1) q ((newSlot ..).trans hq)
      have hqsort := stageTraceIncreasing g hg Script.tree (a+1) [] (by simp)
      rw [List.append_nil] at hqsort
      have hn := (List.pairwise_cons.mp (hqsort.sublist ((shrinksNumbers (shrinksOfSublist
        (branchTraceSublist g Script.tree (a+1)))).cons_cons 0))).2
      rw [← he',MarkedTree.builderMoves] at hn
      rw [branchTrace,ha,hu,hnil,List.append_nil] at he'
      obtain ⟨_,_,hf⟩ := nextLeafAfterSwitch (s := []) he' hn
      cases hf
    obtain ⟨e,es,hee⟩ := List.exists_cons_of_ne_nil hne
    rw [hee] at he
    have hhead := (List.cons.inj he).1
    have hread := (finalStageReads g Script.tree j z hj).1
    rw [hw] at hread
    refine ⟨n,s,?_,?_⟩
    · simp [hee,hhead,Event.number]
    · have htail : es ++ w = s := (List.cons.inj he).2
      change Reads Script.tree (u ++ .cut :: ((stageBatch g Script.tree a).events ++ w)) z at hread
      rw [hee,List.cons_append,hhead,htail] at hread
      exact hread
  obtain ⟨a,s,hnum,hr⟩ := first t ht x hx
  obtain ⟨b,w,hnum',hr'⟩ := first v hv y hy
  have h₁ := (stageInterval g hg Script.tree hnum).2
  have h₂ := (stageInterval g hg Script.tree hnum').1
  exact orderAfterCut ((h₁.trans ((stageBoundMono g Script.tree).monotone htv)).trans_lt h₂) hr hr'

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

def endSignal {A : Type} : Sum A (Script A) → List Event
  | .inl _ => []
  | .inr _ => [.cut]

theorem batchControl {A : Type} (g : ℕ → ℕ) (r : ℕ) (p : Script A) (n : ℕ) :
    ∃ k, (nextBatch g r p n).events.filter control =
      List.replicate k (.architect r) ++ endSignal (nextBatch g r p n).result := by
  induction p generalizing n with
  | done | cut => exact ⟨0,rfl⟩
  | architect t ih =>
    obtain ⟨k,he⟩ := ih r (advance n r)
    exact ⟨k+1,by simpa only [nextBatch,List.filter_cons,control,if_true,List.replicate_succ,
      List.cons_append] using congrArg (List.cons (.architect r)) he⟩
  | builder t ih =>
    obtain ⟨k,he⟩ := ih (g (n+1)) (advance n (g (n+1)))
    exact ⟨k,he⟩

theorem stageControl (g : ℕ → ℕ) (t : ℕ) :
    ∃ k, (stageBatch g Script.tree t).events.filter control =
      List.replicate k (.architect ((stageTable g Script.tree t).bound+1)) ++
        endSignal (stageBatch g Script.tree t).result := by
  unfold stageBatch StageTable.batch
  split
  · exact ⟨0,rfl⟩
  · exact batchControl .. 

def degreeSignals (ds : List ℕ) : List Event :=
  ds.flatMap (fun n => .architect (n-1) :: List.replicate n .cut)

def Remaining (b l : ℕ) (s : List Event) :=
  ∃ ds : List ℕ, ds.length = b ∧ (∀ n ∈ ds, 0 < n) ∧
    s = List.replicate l .cut ++ degreeSignals ds

theorem leafStep {b l k r : ℕ} {s : List Event}
    (h : Remaining b (l+1) (List.replicate k (.architect r) ++ .cut :: s)) :
    Remaining b l s := by
  obtain ⟨ds,hd,hp,he⟩ := h
  cases k with
  | zero => exact ⟨ds,hd,hp,List.cons.inj he |>.2⟩
  | succ => cases he

theorem blockStep {b k r : ℕ} {s : List Event}
    (h : Remaining (b+1) 0 (List.replicate k (.architect r) ++ .cut :: s)) :
    Remaining b r s := by
  obtain ⟨ds,hd,hp,he⟩ := h
  cases ds with
  | nil => cases hd
  | cons d ds =>
    cases d with
    | zero => exact (Nat.lt_irrefl 0 (hp _ List.mem_cons_self)).elim
    | succ d =>
      cases k with
      | zero => cases he
      | succ k =>
        obtain ⟨ha,he'⟩ := List.cons.inj he
        have had : r = d := Event.architect.inj ha
        subst r
        cases k with
        | zero =>
          exact ⟨ds,Nat.succ.inj hd,fun n hn => hp _ (List.mem_cons_of_mem _ hn),
            List.cons.inj he' |>.2⟩
        | succ => cases he'

theorem hasRemainingCut {b l : ℕ} {s : List Event} (h : Remaining b l s)
    (hn : 0 < b+l) : Event.cut ∈ s := by
  obtain ⟨ds,hd,hp,rfl⟩ := h
  cases l with
  | succ l => exact List.mem_append_left _ List.mem_cons_self
  | zero =>
    cases ds with
    | nil => simp_all
    | cons d ds =>
      have hpos := hp d List.mem_cons_self
      cases d with
      | zero => cases hpos
      | succ d => exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)

theorem coneNonempty (g : ℕ → ℕ) (i : ℕ) : (stageCone g i).Nonempty := by
  cases he : (stageTable g Script.tree i).slot i with
  | inl x => exact ⟨x,i,.refl,he⟩
  | inr p =>
    obtain ⟨j,x,hj,hx⟩ := finalDescendant g Script.tree p i he
    exact ⟨x,j,hj.to_reflTransGen,hx⟩

def SlotBudget (g : ℕ → ℕ) (i b l : ℕ) :=
  ∀ j x, Relation.ReflTransGen SlotChild i j →
    (stageTable g Script.tree j).slot j = .inl x →
    ∀ tail, branchTrace g Script.tree j = branchTrace g Script.tree i ++ tail →
      Remaining b l (tail.filter control)

theorem childBudgetStep (g : ℕ → ℕ) {i b l : ℕ} (hc : SlotBudget g i b l)
    (hn : 0 < b+l) (t : ℕ) (hi : (Nat.unpair t).1 = i) :
    (∃ u, branchTrace g Script.tree (t+1) = u ++ [.cut]) ∧
    ∃ k, ∀ j x, Relation.ReflTransGen SlotChild (t+1) j →
      (stageTable g Script.tree j).slot j = .inl x →
      ∀ tail, branchTrace g Script.tree j = branchTrace g Script.tree (t+1) ++ tail →
        Remaining b l (List.replicate k (.architect ((stageTable g Script.tree t).bound+1)) ++
          .cut :: tail.filter control) := by
  have edge : SlotChild i (t+1) := ⟨t,rfl,hi⟩
  have ht : branchTrace g Script.tree (t+1) =
      branchTrace g Script.tree i ++ (stageBatch g Script.tree t).events := by rw [branchTrace,hi]
  obtain ⟨k,hk⟩ := stageControl g t
  have hend := stageBatchEnd g Script.tree t
  cases he : (stageBatch g Script.tree t).result with
  | inl x =>
    have hh := hasRemainingCut (hc _ x (.single edge) ((newSlot ..).trans he) _ ht) hn
    rw [hk,he] at hh
    simp [endSignal] at hh
  | inr p =>
    rw [he] at hend hk
    obtain ⟨u,hu,_⟩ := hend
    refine ⟨⟨branchTrace g Script.tree i ++ u,by rw [ht,hu,List.append_assoc]⟩,k,?_⟩
    intro j x hj hx tail htail
    rw [ht,List.append_assoc] at htail
    have hb := hc j x (hj.head edge) hx _ htail
    simpa only [List.filter_append,hk,endSignal,List.append_assoc,List.singleton_append] using hb

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Ordinal

theorem coneChild (g : ℕ → ℕ) {i t : ℕ} (hp : (Nat.unpair t).1 = i) :
    stageCone g (t+1) ⊆ stageCone g i := by
  rintro x ⟨j,hj,he⟩
  exact ⟨j,hj.head ⟨t,rfl,hp⟩,he⟩

theorem freeStageCone (g : ℕ → ℕ) (hg : StrictMono g) :
    ∀ (b l i : ℕ), (∃ u, branchTrace g Script.tree i = u ++ [.cut]) → SlotBudget g i b l →
      FreeCompletions b l (stageCone g i)
  | 0, 0, i, _, _ => by rw [FreeCompletions]; exact coneNonempty g i
  | b+1, 0, i, _, hc => by
    rw [FreeCompletions]
    intro k
    let t := Nat.pair i k
    have hp : (Nat.unpair t).1 = i := by simp [t]
    have hle : k ≤ t := by simpa [t] using Nat.unpair_right_le (Nat.pair i k)
    obtain ⟨endCut,_,hb⟩ := childBudgetStep g hc (by omega) t hp
    let r := (stageTable g Script.tree t).bound + 1
    refine ⟨r,hle.trans ((stageBoundMono g Script.tree).id_le t) |>.trans (Nat.le_succ _),
      stageCone g (t+1),coneChild g hp,freeStageCone g hg b r _ endCut ?_⟩
    exact fun j x hj hx tail ht => blockStep (hb j x hj hx tail ht)
  | b, l+1, i, ⟨u,hu⟩, hc => by
    rw [FreeCompletions]
    let t (n : ℕ) := Nat.pair i n
    have hp (n : ℕ) : (Nat.unpair (t n)).1 = i := by simp [t]
    refine ⟨fun n => stageCone g (t n+1),fun n => coneChild g (hp n),?_,?_⟩
    · intro n m hnm x hx y hy
      exact orderedStageChildren g hg i u hu (Nat.pair_lt_pair_right i hnm) (hp n) (hp m) hx hy
    · intro n
      obtain ⟨endCut,_,hb⟩ := childBudgetStep g hc (by omega) (t n) (hp n)
      exact freeStageCone g hg b l _ endCut (fun j x hj hx tail ht => leafStep (hb j x hj hx tail ht))
termination_by b l _ _ _ => (b,l)

theorem initialStageBudget (g : ℕ → ℕ) (hg : StrictMono g) (k : ℕ) :
    let t := Nat.pair 0 k
    let b := (stageTable g Script.tree t).bound
    (∃ u, branchTrace g Script.tree (t+1) = u ++ [.cut]) ∧ SlotBudget g (t+1) b (b+1) := by
  let t := Nat.pair 0 k
  let b := (stageTable g Script.tree t).bound
  let r := b+1
  have hp : (Nat.unpair t).1 = 0 := by simp [t]
  have hbatch : stageBatch g Script.tree t = nextBatch g r Script.tree r :=
    stageBatchAtPair g Script.tree 0 k Script.tree rfl
  have hbranch : branchTrace g Script.tree (t+1) = (stageBatch g Script.tree t).events := by
    rw [branchTrace,hp,branchTrace,List.nil_append]
  obtain ⟨a,ha⟩ := batchControl g r (Script.node r Script.block) (advance r r)
  have batchSig : (stageBatch g Script.tree t).events.filter control =
      .architect r :: (List.replicate a (.architect r) ++ endSignal (stageBatch g Script.tree t).result) := by
    rw [hbatch]
    exact congrArg (List.cons (.architect r)) ha
  have afterRoot (j : ℕ) (x : Tree) (hx : (stageTable g Script.tree j).slot j = .inl x)
      (tail : List Event) (ht : branchTrace g Script.tree j = branchTrace g Script.tree (t+1) ++ tail) :
      Remaining r 0 ((List.replicate a (.architect r) ++ endSignal (stageBatch g Script.tree t).result) ++
        tail.filter control) := by
    obtain ⟨ds,hpos,_,he⟩ := finalStageShape g hg j x hx
    have hcontrol : (fun e : Event => e.number.isNone) = control := by funext e; cases e <;> rfl
    rw [hcontrol,ht,hbranch,List.filter_append,batchSig,List.cons_append] at he
    obtain ⟨hr,hs⟩ := List.cons.inj he
    exact ⟨ds,(Event.architect.inj hr).symm,hpos,hs⟩
  have hend := stageBatchEnd g Script.tree t
  cases he : (stageBatch g Script.tree t).result with
  | inl x =>
    have hh := hasRemainingCut (afterRoot (t+1) x ((newSlot ..).trans he) [] (by simp))
      (Nat.zero_lt_succ b)
    simp [he,endSignal] at hh
  | inr p =>
    rw [he] at hend
    obtain ⟨u,hu,_⟩ := hend
    refine ⟨⟨u,hbranch.trans hu⟩,?_⟩
    intro j x _ hx tail ht
    have hs := afterRoot j x hx tail ht
    rw [he] at hs
    apply blockStep (k := a)
    simpa only [endSignal,List.append_assoc,List.singleton_append] using hs

theorem stagedWordsOrderType (g : ℕ → ℕ) (hg : StrictMono g) :
    typeLT (stagedWords g) = (ω : Ordinal.{0}) ^ ω ^ 2 := by
  apply le_antisymm ((monoBound (f := (Subtype.val : stagedWords g → Tree)) (fun _ _ h => h)).trans
    heightTwoOrderType.le)
  rw [sq,opow_mul]
  apply (leOmegaPower (one_lt_opow.mpr ⟨one_lt_omega0,omega0_ne_zero⟩)).mpr
  intro k
  let t := Nat.pair 0 k
  let b := (stageTable g Script.tree t).bound
  have hle : k ≤ t := by simpa [t] using Nat.unpair_right_le (Nat.pair 0 k)
  have hb : k ≤ b := hle.trans ((stageBoundMono g Script.tree).id_le t)
  obtain ⟨hend,hbudget⟩ := initialStageBudget g hg k
  have hfree := freeStageCone g hg b (b+1) (t+1) hend hbudget
  have hbound := freeCompletionsBound b (b+1) _ hfree
  have hsub : stageCone g (t+1) ⊆ stagedWords g := by
    rintro x ⟨j,_,hj⟩
    exact ⟨j,hj⟩
  refine le_trans ?_ (hbound.trans (monoBound (f := Set.inclusion hsub) (fun _ _ h => h)))
  calc ((ω : Ordinal.{0}) ^ (ω : Ordinal)) ^ k ≤ (ω ^ (ω : Ordinal)) ^ b := by
         rw [← opow_natCast,← opow_natCast]
         exact opow_le_opow_right (opow_pos _ omega0_pos) (Nat.cast_le.mpr hb)
       _ ≤ _ := by
         conv_lhs => rw [← mul_one ((ω ^ (ω : Ordinal)) ^ b)]
         exact (isNormal_mul_right (pow_pos (opow_pos _ omega0_pos) b)).monotone
           (Order.one_le_iff_pos.mpr (pow_pos omega0_pos (b+1)))

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- Splitting before an ordinary event never separates a marked leaf from
-- its switch. This permits coarsening each chronological run separately.
theorem LeafMask.splitAt {k : ℕ → Bool} {s t : List Event} (h : LeafMask k s t)
    (p q : List Event) (ht : t = p ++ q) (hq : ∀ u, q ≠ .cut :: u) :
    ∃ a b, s = a ++ b ∧ LeafMask k a p ∧ LeafMask k b q := by
  induction h generalizing p with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp ht.symm
    exact ⟨[],[],rfl,.nil,.nil⟩
  | dropBuilder x h ih =>
    cases p with
    | nil =>
      simp only [List.nil_append] at ht
      subst q
      exact ⟨[],_,rfl,.nil,LeafMask.dropBuilder x h⟩
    | cons e p =>
      obtain ⟨rfl,htail⟩ := List.cons.inj ht
      obtain ⟨a,b,rfl,ha,hb⟩ := ih p htail
      exact ⟨a,b,rfl,.dropBuilder x ha,hb⟩
  | dropArchitect x h ih =>
    cases p with
    | nil =>
      simp only [List.nil_append] at ht
      subst q
      exact ⟨[],_,rfl,.nil,LeafMask.dropArchitect x h⟩
    | cons e p =>
      obtain ⟨rfl,htail⟩ := List.cons.inj ht
      obtain ⟨a,b,rfl,ha,hb⟩ := ih p htail
      exact ⟨a,b,rfl,.dropArchitect x ha,hb⟩
  | builder x h ih =>
    cases p with
    | nil =>
      simp only [List.nil_append] at ht
      subst q
      exact ⟨[],_,rfl,.nil,LeafMask.builder x h⟩
    | cons e p =>
      obtain ⟨rfl,htail⟩ := List.cons.inj ht
      obtain ⟨a,b,rfl,ha,hb⟩ := ih p htail
      exact ⟨.builder x :: a,b,rfl,.builder x ha,hb⟩
  | architect hab h ih =>
    cases p with
    | nil =>
      simp only [List.nil_append] at ht
      subst q
      exact ⟨[],_,rfl,.nil,LeafMask.architect hab h⟩
    | cons e p =>
      obtain ⟨rfl,htail⟩ := List.cons.inj ht
      obtain ⟨a,b,rfl,ha,hb⟩ := ih p htail
      exact ⟨.architect _ :: a,b,rfl,.architect hab ha,hb⟩
  | leaf x h ih =>
    cases p with
    | nil =>
      simp only [List.nil_append] at ht
      subst q
      exact ⟨[],_,rfl,.nil,LeafMask.leaf x h⟩
    | cons e p =>
      obtain ⟨rfl,htail⟩ := List.cons.inj ht
      cases p with
      | nil => exact (hq _ htail.symm).elim
      | cons e p =>
        obtain ⟨rfl,htail'⟩ := List.cons.inj htail
        obtain ⟨a,b,rfl,ha,hb⟩ := ih p htail'
        exact ⟨.builder x :: (if k x then [.cut] else []) ++ a,b,by simp [List.append_assoc],
          .leaf x ha,hb⟩

theorem LeafMask.noSwitch {k : ℕ → Bool} {s t : List Event} (h : LeafMask k s t)
    (hn : ∀ n ∈ t.filterMap Event.number, k n = false) : Event.cut ∉ s := by
  induction h with
  | nil => exact List.not_mem_nil
  | dropArchitect n _ ih => exact ih hn
  | dropBuilder x _ ih => exact ih (fun n hm => hn _ (List.mem_cons_of_mem x hm))
  | architect hab _ ih => simpa using ih hn
  | builder x _ ih => simpa using ih (fun n hm => hn _ (List.mem_cons_of_mem x hm))
  | leaf x _ ih =>
    have hx := hn x List.mem_cons_self
    simpa [hx] using ih (fun n hm => hn _ (List.mem_cons_of_mem x hm))

theorem LeafMask.markOnly {k : ℕ → Bool} {s : List Event} {x : ℕ}
    (h : LeafMask k s [.builder x,.cut]) (hx : k x = true) : s = [.builder x,.cut] := by
  cases h with
  | dropBuilder _ h => cases h
  | builder _ h => cases h
  | leaf _ h => cases h; simp [hx]

theorem LeafMask.lastSwitch {k : ℕ → Bool} {s p : List Event} {x : ℕ}
    (h : LeafMask k s (p ++ [.builder x,.cut])) (hx : k x = true)
    (hn : ∀ n ∈ p.filterMap Event.number, k n = false) :
    ∃ a, s = a ++ [.cut] ∧ Event.cut ∉ a ∧ Shrinks a (p ++ [.builder x,.cut]) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.splitAt p [.builder x,.cut] rfl (by simp)
  obtain rfl := hb.markOnly hx
  refine ⟨a ++ [.builder x],by simp,by simp [ha.noSwitch hn],?_⟩
  exact ha.shrinks.append (.builder x (.skip .cut .nil))

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem Weave.flip {c b : Bool} {l r s : List Event} (h : Weave c l r s b) :
    Weave (!c) r l s (!b) := by
  induction h with
  | finishLeft h => exact .finishRight h
  | finishRight h => exact .finishLeft h
  | leftMove he _ ih => exact .rightMove he ih
  | rightMove he _ ih => exact .leftMove he ih
  | leftCut _ ih => exact .rightCut ih
  | rightCut _ ih => exact .leftCut ih

def sideRuns : List (List Event) → List Event
  | [] => []
  | [p] => p
  | p :: _ :: rs => p ++ sideRuns rs

def StartsClean (p : List Event) := ∀ u, p ≠ .cut :: u

theorem startsAppend {a b : List Event} (ha : StartsClean a) (hb : StartsClean b) :
    StartsClean (a ++ b) := by
  cases a with
  | nil => exact hb
  | cons e es =>
    intro u he
    have hh := (List.cons.inj he).1
    exact ha es (hh ▸ rfl)

theorem startsSide : ∀ (rs : List (List Event)), (∀ p ∈ rs, StartsClean p) →
    StartsClean (sideRuns rs)
  | [], _ => by intro _ h; cases h
  | [p], h => h _ List.mem_cons_self
  | p :: q :: rs, h => startsAppend (h _ List.mem_cons_self) (startsSide rs
      (fun x hx => h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

def RunChoice (k : ℕ → Bool) : List (List Event) → Prop
  | [] => True
  | [p] => ∀ n ∈ p.filterMap Event.number, k n = false
  | [p,q] => (∀ n ∈ p.filterMap Event.number, k n = false) ∧
      ∀ n ∈ q.filterMap Event.number, k n = false
  | p :: q :: r :: rs =>
    (∃ pre x, p = pre ++ [.builder x,.cut] ∧ k x = true ∧
      ∀ n ∈ pre.filterMap Event.number, k n = false) ∧ RunChoice k (q :: r :: rs)

theorem maskNil {k : ℕ → Bool} {s : List Event} (h : LeafMask k s []) : s = [] := by
  cases h; rfl

theorem weaveRunChoice (k : ℕ → Bool) (rs : List (List Event)) {l r : List Event}
    (hc : RunChoice k rs) (heads : ∀ p ∈ rs, StartsClean p)
    (hl : LeafMask k l (sideRuns rs)) (hr : LeafMask k r (sideRuns rs.tail)) :
    ∃ s b, Weave true l r s b ∧ Shrinks s rs.flatten := by
  induction rs generalizing l r with
  | nil =>
    obtain rfl := maskNil hl
    obtain rfl := maskNil hr
    exact ⟨[],false,.finishLeft (by simp),.nil⟩
  | cons p rs ih =>
    cases rs with
    | nil =>
      obtain rfl := maskNil hr
      refine ⟨l,false,?_,?_⟩
      · simpa using (movesBeforeWeave l (hl.noSwitch hc)).1
          (.finishLeft List.not_mem_nil : Weave true [] [] [] false)
      · simpa [sideRuns] using hl.shrinks
    | cons q rest =>
      cases rest with
      | nil =>
        change LeafMask k l (p ++ []) at hl
        rw [List.append_nil] at hl
        change LeafMask k r q at hr
        refine ⟨l++r,false,?_,by simpa using hl.shrinks.append hr.shrinks⟩
        simpa using (movesBeforeWeave l (hl.noSwitch hc.1)).1 (.finishLeft (hr.noSwitch hc.2))
      | cons z rs =>
        have htail := fun x hx => heads x (List.mem_cons_of_mem p hx)
        have hhead := startsSide (z :: rs) (fun x hx => htail x (List.mem_cons_of_mem q hx))
        obtain ⟨a,b,rfl,ha,hb⟩ := hl.splitAt p (sideRuns (z::rs)) rfl hhead
        obtain ⟨⟨pre,x,rfl,hx,hn⟩,hrest⟩ := hc
        obtain ⟨a',rfl,hac,hsh⟩ := ha.lastSwitch hx hn
        obtain ⟨s,c,hw,hshr⟩ := ih hrest htail hr hb
        refine ⟨a'++s,!c,?_,hsh.append hshr⟩
        simpa only [List.append_assoc,List.singleton_append] using
          (movesBeforeWeave a' hac).1 (.leftCut hw.flip)

def HasRunEnds : List (List Event) → Prop
  | p :: q :: r :: rs => (∃ pre, ∃ x : ℕ, p = pre ++ [.builder x,.cut]) ∧ HasRunEnds (q :: r :: rs)
  | _ => True

theorem runChoiceCongr {k f : ℕ → Bool} (rs : List (List Event)) (h : RunChoice k rs)
    (he : ∀ n ∈ rs.flatten.filterMap Event.number, f n = k n) : RunChoice f rs := by
  induction rs with
  | nil => trivial
  | cons p rs ih =>
    have hp (n : ℕ) (hn : n ∈ p.filterMap Event.number) := he n (by rw [List.flatten_cons,List.filterMap_append]; exact List.mem_append_left _ hn)
    have hr (n : ℕ) (hn : n ∈ rs.flatten.filterMap Event.number) := he n (by rw [List.flatten_cons,List.filterMap_append]; exact List.mem_append_right _ hn)
    cases rs with
    | nil => exact fun n hn => (hp n hn).trans (h n hn)
    | cons q rs =>
      cases rs with
      | nil =>
        refine ⟨fun n hn => (hp n hn).trans (h.1 n hn),fun n hn => ?_⟩
        exact (hr n (by simpa using hn)).trans (h.2 n hn)
      | cons z rs =>
        obtain ⟨⟨pre,x,rfl,hx,hn⟩,hc⟩ := h
        refine ⟨⟨pre,x,rfl,(hp x (by simp [Event.number])).trans hx,?_⟩,ih hc hr⟩
        intro n hm
        exact (hp n (by simp [hm])).trans (hn n hm)

theorem chooseRunCuts (rs : List (List Event)) (good : HasRunEnds rs)
    (sorted : (rs.flatten.filterMap Event.number).Pairwise (· < ·)) : ∃ k, RunChoice k rs := by
  induction rs with
  | nil => exact ⟨fun _ => false,trivial⟩
  | cons p rs ih =>
    cases rs with
    | nil => exact ⟨fun _ => false,fun _ _ => rfl⟩
    | cons q rs =>
      cases rs with
      | nil => exact ⟨fun _ => false,fun _ _ => rfl,fun _ _ => rfl⟩
      | cons z rs =>
        obtain ⟨⟨pre,x,rfl⟩,hrest⟩ := good
        let r := q :: z :: rs
        have hs : ((pre.filterMap Event.number ++ [x]) ++ r.flatten.filterMap Event.number).Pairwise (· < ·) := by
          simpa only [r,List.flatten_cons,List.filterMap_append,List.filterMap_cons,Event.number,List.filterMap_nil] using sorted
        obtain ⟨hp,ht,hcross⟩ := List.pairwise_append.mp hs
        obtain ⟨k,hk⟩ := ih hrest ht
        let f (n : ℕ) := if n ≤ x then decide (n = x) else k n
        refine ⟨f,⟨pre,x,rfl,by simp [f],?_⟩,runChoiceCongr r hk ?_⟩
        · intro n hn
          have hl := (List.pairwise_append.mp hp).2.2 n hn x (by simp)
          simp [f,hl.le,hl.ne]
        · intro n hn
          have hl := hcross x (by simp) n hn
          simp [f,hl.not_ge]

end Erdos591Proof.HeightTwoGame
