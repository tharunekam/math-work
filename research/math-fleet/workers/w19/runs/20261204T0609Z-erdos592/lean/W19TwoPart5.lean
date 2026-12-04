/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart4


namespace Erdos591Proof.HeightTwoGame

def Event.value : Event → ℕ
  | .architect n | .builder n => n
  | .cut => 0

-- The cutoff is indexed by the moves in the actual two-tree play. A
-- coarsening changes this history, so timeliness is checked after weaving.
def Timely (f : ℕ → ℕ) (cutoff : List ℕ → ℕ) (past : List ℕ) : List Event → Prop
  | [] => True
  | .architect n :: s => Timely f cutoff (past ++ [n]) s
  | .builder n :: s =>
      (∃ k ≥ cutoff past, f k = n) ∧ Timely f cutoff (past ++ [n]) s
  | .cut :: _ => False

def Prescribed (action : List ℕ → ℕ) (past : List ℕ) : List Event → Prop
  | [] => True
  | .architect n :: s => n = action past ∧ Prescribed action (past ++ [n]) s
  | .builder n :: s => Prescribed action (past ++ [n]) s
  | .cut :: _ => False

theorem timelyPlay {A : Type} (P : A → Prop) (root : PairGame)
    (f : ℕ → ℕ) (win : Bool) (policy : PairGame.Policy) {p : LabelledGame A} {s a}
    (w : Follows p s a) (past : List ℕ) (ht : Timely f policy.cutoff past s)
    (ha : win = true → Prescribed policy.action past s)
    (he : root.position past = p.score P) :
    root.Plays f win policy past (s.map Event.value) ∧
      root.position (past ++ s.map Event.value) = .terminal (P a) := by
  induction w generalizing past with
  | done => exact ⟨trivial,by simpa [LabelledGame.score] using he⟩
  | @architect t n s a hw ih =>
    have hn : root.position (past ++ [n]) = (t n).score P := by
      rw [PairGame.position_append,he]
      rfl
    obtain ⟨hm,he'⟩ := ih _ ht (fun hw => (ha hw).2) hn
    refine ⟨⟨?_,hm⟩,?_⟩
    · rw [he]
      exact fun hw => (ha hw).1
    · simpa [Event.value] using he'
  | @builder t n s a hw ih =>
    have hn : root.position (past ++ [n]) = (t n).score P := by
      rw [PairGame.position_append,he]
      rfl
    obtain ⟨hm,he'⟩ := ih _ ht.2 ha hn
    refine ⟨⟨?_,hm⟩,?_⟩
    · rw [he]
      exact ht.1
    · simpa [Event.value] using he'

theorem builderNonedges (G : SimpleGraph Tree) (f : ℕ → ℕ)
    (lose : (game.score (fun x => ∃ b, wins G b x)).outcome f false) :
    ∃ cutoff : List ℕ → ℕ, ∀ (t u : MarkedTree) (s : List Event) (b : Bool),
      t.consistent → u.consistent → Weave true t.moves u.moves s b →
      (0 :: s.filterMap Event.number).Pairwise (· < ·) →
      Timely f cutoff [] s → ¬ G.Adj t.word u.word := by
  let P (x : Option (Tree × Tree × Bool)) := ∃ b, wins G b x
  let root := game.score P
  obtain ⟨policy,hp⟩ := PairGame.policyOfOutcome root f false lose
  refine ⟨policy.cutoff,?_⟩
  intro t u s b ht hu hw hs htime edge
  have h := followsGame t u ht hu s b hw hs
  obtain ⟨legal,terminal⟩ := timelyPlay P root f false policy h [] htime
    (fun hw => Bool.noConfusion hw) rfl
  have hv := hp _ legal
  simp only [List.nil_append] at terminal
  rw [terminal] at hv
  exact hv ⟨b,edge,rfl⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

def histories (cap : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l+1 => insert [] (((Finset.range (cap+1)) ×ˢ histories cap l).image fun p => p.1 :: p.2)

theorem historyMem (cap l : ℕ) (p : List ℕ) (hl : p.length ≤ l)
    (hb : ∀ x ∈ p, x ≤ cap) : p ∈ histories cap l := by
  induction l generalizing p with
  | zero =>
    have he : p = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    simp [he,histories]
  | succ l ih =>
    cases p with
    | nil => simp [histories]
    | cons x xs =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨(x,xs),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x List.mem_cons_self))
      · exact ih _ (Nat.le_of_succ_le_succ hl) (fun j hj => hb j (List.mem_cons_of_mem _ hj))

-- Sufficiently late is uniform over all subplays of bounded length using
-- bounded moves. Both bounds include the Architect's branching choices.
theorem thinCutoffs (cutoff : List ℕ → ℕ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ k (p : List ℕ), p.length ≤ k →
      (∀ x ∈ p, x ≤ k) → cutoff p ≤ h k := by
  let M (k : ℕ) := (histories k k).sup cutoff
  let h : ℕ → ℕ := Nat.rec (M 0) fun k v => max (v+1) (M (k+1))
  have hm (k : ℕ) : M k ≤ h k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨h,strictMono_nat_of_lt_succ (fun k => (Nat.lt_succ_self _).trans_le (le_max_left _ _)),?_⟩
  intro k p hl hb
  exact (Finset.le_sup (historyMem k k p hl hb)).trans (hm k)

def Spaced (g : ℕ → ℕ) (past : List ℕ) : List Event → Prop
  | [] => True
  | .architect n :: s => Spaced g (past ++ [n]) s
  | .builder n :: s =>
      (∃ k, past.length ≤ k ∧ (∀ x ∈ past, x ≤ k) ∧ g k = n) ∧
        Spaced g (past ++ [n]) s
  | .cut :: _ => False

theorem spacedTimely {h : ℕ → ℕ} {cutoff : List ℕ → ℕ}
    (hc : ∀ k (p : List ℕ), p.length ≤ k → (∀ x ∈ p, x ≤ k) → cutoff p ≤ h k)
    (f : ℕ → ℕ) (s : List Event) (p : List ℕ) (hs : Spaced (f ∘ h) p s) :
    Timely f cutoff p s := by
  induction s generalizing p with
  | nil => trivial
  | cons e s ih =>
    cases e with
    | cut => exact hs
    | architect n => exact ih _ hs
    | builder n =>
      obtain ⟨⟨k,hl,hb,he⟩,hr⟩ := hs
      exact ⟨⟨h k,hc k p hl hb,he⟩,ih _ hr⟩

theorem spacedBuilderNonedges (G : SimpleGraph Tree) (f : ℕ → ℕ) (hf : StrictMono f)
    (lose : (game.score (fun x => ∃ b, wins G b x)).outcome f false) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ Set.range g ⊆ Set.range f ∧
      ∀ (t u : MarkedTree) (s : List Event) (b : Bool),
        t.consistent → u.consistent → Weave true t.moves u.moves s b →
        (0 :: s.filterMap Event.number).Pairwise (· < ·) →
        Spaced g [] s → ¬ G.Adj t.word u.word := by
  obtain ⟨c,hc⟩ := builderNonedges G f lose
  obtain ⟨h,hh,hbound⟩ := thinCutoffs c
  refine ⟨f ∘ h,hf.comp hh,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨h i,rfl⟩
  · intro t u s b ht hu hw hs hspace
    exact hc t u s b ht hu hw hs (spacedTimely hbound f s [] hspace)

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Ordinal Set Script

-- A property of the numerical tree construction alone: after projection to
-- any two unequal levels, their retained decorations describe a spaced play.
def SpacedFamily (g : ℕ → ℕ) :=
  ∃ X : Set Tree, typeLT X = (ω : Ordinal.{0}) ^ ω ^ 2 ∧
    ∀ x ∈ X, ∀ y ∈ X, x.len < y.len →
      ∃ (t u : MarkedTree) (s : List Event) (b : Bool),
        t.word = x ∧ u.word = y ∧ t.consistent ∧ u.consistent ∧
        Weave true t.moves u.moves s b ∧ (0 :: s.filterMap Event.number).Pairwise (· < ·) ∧
        Spaced g [] s

theorem builderCopyOfSpacedFamily (G : SimpleGraph Tree)
    (lev : ∀ x y : Tree, x.len = y.len → ¬ G.Adj x y)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (lose : (game.score (fun x => ∃ b, wins G b x)).outcome f false)
    (families : ∀ g : ℕ → ℕ, StrictMono g → SpacedFamily g) : IndependentCopy G := by
  obtain ⟨g,hg,_,hn⟩ := spacedBuilderNonedges G f hf lose
  obtain ⟨X,hX,hpair⟩ := families g hg
  have ordered (x y : X) (hlt : x.val.len < y.val.len) : ¬ G.Adj x.val y.val := by
    obtain ⟨t,u,s,b,hx,hy,ht,hu,hw,hs,hspace⟩ := hpair _ x.property _ y.property hlt
    rw [← hx,← hy]
    exact hn _ _ _ _ ht hu hw hs hspace
  obtain ⟨e,he⟩ := fit (heightTwoOrderType.trans hX.symm).le
  refine ⟨fun x => (e x).val,fun _ _ h => he h,?_⟩
  intro x y
  rcases lt_trichotomy (e x).val.len (e y).val.len with hl | hl | hl
  · exact ordered _ _ hl
  · exact lev _ _ hl
  · exact fun edge => ordered _ _ hl edge.symm

universe v

theorem ramseyOfConstructions
    (families : ∀ g : ℕ → ℕ, StrictMono g → SpacedFamily g)
    (triangle : ∀ (G : SimpleGraph Tree) (f : ℕ → ℕ), StrictMono f →
      ∀ (d : ℕ) (b : Bool),
      ((increasing ((node (d+1) block).interleave tree) 0).score (wins G b)).outcome f true →
        ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :
    OrdinalCardinalRamsey ((ω : Ordinal.{v}) ^ ω ^ 2) (ω ^ ω ^ 2) 3 := by
  apply ordinalRamseyOfLevelGraphs
  intro G hg lev
  obtain h | ⟨f,hf,hw⟩ := openingCases G hg
  · exact h
  rcases hw with ⟨d,b,hd⟩ | h
  · obtain ⟨x,y,z,hxy,hxz,hyz⟩ := triangle G f hf d b hd
    exact (hg {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)).elim
  · exact builderCopyOfSpacedFamily G lev f hf h families

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- One bound controls both the number of moves played and their maximum.
-- Cuts are bookkeeping events and do not consume an integer.
def advance (bound n : ℕ) := max (bound+1) n

def Room (g : ℕ → ℕ) (bound : ℕ) : List Event → Prop
  | [] => True
  | .cut :: s => Room g bound s
  | .architect n :: s => Room g (advance bound n) s
  | .builder n :: s => (∃ k ≥ bound, g k = n) ∧ Room g (advance bound n) s

theorem roomMono {g : ℕ → ℕ} (s : List Event) {a b : ℕ} (hab : a ≤ b)
    (h : Room g b s) : Room g a s := by
  induction s generalizing a b with
  | nil => trivial
  | cons e s ih =>
    cases e with
    | cut => exact ih hab h
    | architect n => exact ih (max_le_max (Nat.succ_le_succ hab) le_rfl) h
    | builder n =>
      obtain ⟨⟨k,hk,he⟩,hr⟩ := h
      exact ⟨⟨k,hab.trans hk,he⟩,ih (max_le_max (Nat.succ_le_succ hab) le_rfl) hr⟩

inductive Shrinks : List Event → List Event → Prop
  | nil : Shrinks [] []
  | skip {s t} (e) : Shrinks s t → Shrinks s (e :: t)
  | cut {s t} : Shrinks s t → Shrinks (.cut :: s) (.cut :: t)
  | builder {s t} (n) : Shrinks s t → Shrinks (.builder n :: s) (.builder n :: t)
  | architect {s t a b} : a ≤ b → Shrinks s t →
      Shrinks (.architect a :: s) (.architect b :: t)

theorem Shrinks.room {g : ℕ → ℕ} {s t : List Event} (h : Shrinks s t) (n : ℕ)
    (ht : Room g n t) : Room g n s := by
  induction h generalizing n with
  | nil => trivial
  | skip e _ ih =>
    cases e with
    | cut => exact ih n ht
    | architect k => exact roomMono _ ((Nat.le_succ _).trans (le_max_left _ _)) (ih _ ht)
    | builder k => exact roomMono _ ((Nat.le_succ _).trans (le_max_left _ _)) (ih _ ht.2)
  | cut _ ih => exact ih n ht
  | builder k _ ih => exact ⟨ht.1,ih _ ht.2⟩
  | @architect s t a b hab _ ih =>
    change Room g (advance n a) s
    exact roomMono s (max_le_max (le_refl (n+1)) hab) (ih (advance n b) ht)

theorem spacedOfRoom {g : ℕ → ℕ} (s : List Event) (p : List ℕ) (n : ℕ)
    (hr : Room g n s) (hn : Event.cut ∉ s) (hl : p.length ≤ n) (hb : ∀ j ∈ p, j ≤ n) :
    Spaced g p s := by
  induction s generalizing p n with
  | nil => trivial
  | cons e s ih =>
    have tail := fun (h : Event.cut ∈ s) => hn (List.mem_cons_of_mem e h)
    have next (v : ℕ) : (p ++ [v]).length ≤ advance n v ∧
        ∀ j ∈ p ++ [v], j ≤ advance n v := by
      refine ⟨by simpa only [List.length_append,List.length_singleton,advance] using
        (Nat.succ_le_succ hl).trans (le_max_left (n+1) v),?_⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact (hb j hj).trans ((Nat.le_succ _).trans (le_max_left _ _))
      · rw [List.mem_singleton.mp hj]
        exact le_max_right _ _
    cases e with
    | cut => exact (hn List.mem_cons_self).elim
    | architect v => exact ih _ _ hr tail (next v).1 (next v).2
    | builder v =>
      obtain ⟨⟨k,hk,he⟩,ht⟩ := hr
      exact ⟨⟨k,hl.trans hk,fun j hj => (hb j hj).trans hk,he⟩,
        ih _ _ ht tail (next v).1 (next v).2⟩

-- Construct a single cell of a partial tree. Branching choices are assigned
-- the requested stage rank. A new Builder integer is drawn above every
-- preceding move and above the rank, including at unmarked filler nodes.
structure Batch (A : Type) where
  events : List Event
  bound : ℕ
  result : Sum A (Script A)

def nextBatch {A : Type} (g : ℕ → ℕ) (rank : ℕ) (p : Script A) (n : ℕ) : Batch A :=
  match p with
  | .done x => ⟨[],n,.inl x⟩
  | .cut t => ⟨[.cut],n,.inr t⟩
  | .architect t =>
    let b := nextBatch g rank (t rank) (advance n rank)
    {b with events := .architect rank :: b.events}
  | .builder t =>
    let v := g (n+1)
    let b := nextBatch g rank (t v) (advance n v)
    {b with events := .builder v :: b.events}

theorem nextBatchRoom {A : Type} (g : ℕ → ℕ) (rank : ℕ) (p : Script A) (n : ℕ)
    (s : List Event) (hr : Room g (nextBatch g rank p n).bound s) :
    Room g n ((nextBatch g rank p n).events ++ s) := by
  induction p generalizing n with
  | done | cut => exact hr
  | architect t ih => exact ih _ _ hr
  | builder t ih => exact ⟨⟨n+1,Nat.le_succ _,rfl⟩,ih _ _ hr⟩

theorem nextBatchReads {A : Type} (g : ℕ → ℕ) (rank : ℕ) (p : Script A) (n : ℕ)
    (s : List Event) (x : A)
    (h : match (nextBatch g rank p n).result with
      | .inl y => s = [] ∧ y = x
      | .inr t => Reads t s x) :
    Reads p ((nextBatch g rank p n).events ++ s) x := by
  induction p generalizing n with
  | done y =>
    obtain ⟨rfl,rfl⟩ := h
    exact .done _
  | cut t => exact .cut h
  | architect t ih => exact .architect (ih _ _ h)
  | builder t ih => exact .builder (ih _ _ h)

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem Shrinks.refl (s : List Event) : Shrinks s s := by
  induction s with
  | nil => exact .nil
  | cons e s ih =>
    cases e with
    | architect n => exact .architect le_rfl ih
    | builder n => exact .builder n ih
    | cut => exact .cut ih

theorem Shrinks.append {s t u v : List Event} (h : Shrinks s t) (k : Shrinks u v) :
    Shrinks (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact k
  | skip e _ ih => exact .skip e ih
  | cut _ ih => exact .cut ih
  | builder n _ ih => exact .builder n ih
  | architect hab _ ih => exact .architect hab ih

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- Slot zero is the root. At time t the table creates slot t+1, extending
-- the slot with index (Nat.unpair t).1. Old slots stay available for reuse.
structure StageTable (A : Type) where
  slot : ℕ → Sum A (Script A)
  bound : ℕ

def StageTable.batch {A : Type} (g : ℕ → ℕ) (T : StageTable A) (t : ℕ) : Batch A :=
  match T.slot (Nat.unpair t).1 with
  | .inl x => ⟨[], T.bound + 1, .inl x⟩
  | .inr p => nextBatch g (T.bound + 1) p (T.bound + 1)

def stageTable {A : Type} (g : ℕ → ℕ) (root : Script A) : ℕ → StageTable A
  | 0 => ⟨fun _ => .inr root, 0⟩
  | t+1 =>
    let T := stageTable g root t
    let b := T.batch g t
    ⟨Function.update T.slot (t+1) b.result, b.bound⟩

def stageBatch {A : Type} (g : ℕ → ℕ) (root : Script A) (t : ℕ) :=
  (stageTable g root t).batch g t

theorem stableSlot {A : Type} (g : ℕ → ℕ) (root : Script A) {i t : ℕ} (h : i ≤ t) :
    (stageTable g root t).slot i = (stageTable g root i).slot i := by
  induction h with
  | refl => rfl
  | step h ih =>
    simpa only [stageTable, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le h))] using ih

theorem newSlot {A : Type} (g : ℕ → ℕ) (root : Script A) (t : ℕ) :
    (stageTable g root (t+1)).slot (t+1) = (stageBatch g root t).result := by
  simp [stageTable, stageBatch]

theorem stageBatchAtPair {A : Type} (g : ℕ → ℕ) (root : Script A) (i k : ℕ)
    (p : Script A) (hp : (stageTable g root i).slot i = .inr p) :
    let t := Nat.pair i k
    let rank := (stageTable g root t).bound + 1
    stageBatch g root t = nextBatch g rank p rank := by
  simp [stageBatch, StageTable.batch, stableSlot g root (Nat.left_le_pair i k), hp]

theorem nextBound {A : Type} (g : ℕ → ℕ) (r : ℕ) (p : Script A) (n : ℕ) :
    n ≤ (nextBatch g r p n).bound := by
  induction p generalizing n with
  | done | cut => exact le_rfl
  | architect t ih => exact ((Nat.le_succ n).trans (le_max_left _ _)).trans (ih _ _)
  | builder t ih => exact ((Nat.le_succ n).trans (le_max_left _ _)).trans (ih _ _)

theorem stageBoundMono {A : Type} (g : ℕ → ℕ) (root : Script A) :
    StrictMono (fun t => (stageTable g root t).bound) := by
  apply strictMono_nat_of_lt_succ
  intro t
  change (stageTable g root t).bound < ((stageTable g root t).batch g t).bound
  unfold StageTable.batch
  split
  · exact Nat.lt_succ_self _
  · exact nextBound _ _ _ _

theorem batchIncreasing {A : Type} (g : ℕ → ℕ) (hg : StrictMono g)
    (r : ℕ) (p : Script A) (n : ℕ) (tail : List ℕ)
    (ht : ((nextBatch g r p n).bound :: tail).Pairwise (· < ·)) :
    (n :: ((nextBatch g r p n).events.filterMap Event.number ++ tail)).Pairwise (· < ·) := by
  have weaken {a b : ℕ} {l : List ℕ} (hab : a ≤ b)
      (hl : (b :: l).Pairwise (· < ·)) : (a :: l).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => hab.trans_lt ((List.pairwise_cons.mp hl).1 x hx),
      (List.pairwise_cons.mp hl).2⟩
  induction p generalizing n with
  | done | cut => exact ht
  | architect t ih =>
    exact weaken ((Nat.le_succ n).trans (le_max_left _ _)) (ih _ _ ht)
  | builder t ih =>
    let x := g (n+1)
    have hx : n < x := hg.id_le (n+1)
    have hl := weaken (le_max_right (n+1) x) (ih x (advance n x) ht)
    exact List.pairwise_cons.mpr ⟨fun j hj => by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hx
      · exact hx.trans ((List.pairwise_cons.mp hl).1 j hj), hl⟩

def stageTrace {A : Type} (g : ℕ → ℕ) (root : Script A) : ℕ → List Event
  | 0 => []
  | t+1 => stageTrace g root t ++ (stageBatch g root t).events

theorem stageTraceRoom {A : Type} (g : ℕ → ℕ) (root : Script A) (t : ℕ)
    (s : List Event) (h : Room g (stageTable g root t).bound s) :
    Room g 0 (stageTrace g root t ++ s) := by
  induction t generalizing s with
  | zero => exact h
  | succ t ih =>
    rw [stageTrace,List.append_assoc]
    apply ih
    change Room g (stageTable g root t).bound (((stageTable g root t).batch g t).events ++ s)
    change Room g ((stageTable g root t).batch g t).bound s at h
    unfold StageTable.batch at *
    split at h <;> rename_i he
    · exact roomMono _ (Nat.le_succ _) h
    · exact roomMono _ (Nat.le_succ _) (nextBatchRoom _ _ _ _ _ h)

theorem stageTraceIncreasing {A : Type} (g : ℕ → ℕ) (hg : StrictMono g)
    (root : Script A) (t : ℕ) (s : List ℕ)
    (h : ((stageTable g root t).bound :: s).Pairwise (· < ·)) :
    (0 :: ((stageTrace g root t).filterMap Event.number ++ s)).Pairwise (· < ·) := by
  induction t generalizing s with
  | zero => exact h
  | succ t ih =>
    rw [stageTrace,List.filterMap_append,List.append_assoc]
    apply ih
    have weaken {n : ℕ} {l : List ℕ} (h : ((n+1) :: l).Pairwise (· < ·)) :
        (n :: l).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun _ hx => (Nat.le_succ _).trans_lt
        ((List.pairwise_cons.mp h).1 _ hx), (List.pairwise_cons.mp h).2⟩
    apply weaken
    change (((stageTable g root t).bound + 1) ::
      (((stageTable g root t).batch g t).events.filterMap Event.number ++ s)).Pairwise (· < ·)
    change (((stageTable g root t).batch g t).bound :: s).Pairwise (· < ·) at h
    unfold StageTable.batch at *
    split at h <;> rename_i he
    · exact h
    · exact batchIncreasing g hg _ _ _ _ h

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

def branchTrace {A : Type} (g : ℕ → ℕ) (root : Script A) : ℕ → List Event
  | 0 => []
  | t+1 => branchTrace g root (Nat.unpair t).1 ++ (stageBatch g root t).events
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le _)

theorem stageTraceExtends {A : Type} (g : ℕ → ℕ) (root : Script A) {i t : ℕ}
    (hit : i ≤ t) : (stageTrace g root i).Sublist (stageTrace g root t) := by
  induction hit with
  | refl => exact List.Sublist.refl _
  | step h ih => exact ih.trans (List.sublist_append_left _ _)

theorem branchTraceSublist {A : Type} (g : ℕ → ℕ) (root : Script A) (i : ℕ) :
    (branchTrace g root i).Sublist (stageTrace g root i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [branchTrace,stageTrace]
    | succ t =>
      rw [branchTrace,stageTrace]
      exact ((ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t))).trans
        (stageTraceExtends g root (Nat.unpair_left_le t))).append (List.Sublist.refl _)

theorem shrinksOfSublist {s t : List Event} (h : s.Sublist t) : Shrinks s t := by
  induction h with
  | slnil => exact .nil
  | cons e _ ih => exact .skip e ih
  | cons_cons e _ ih =>
    cases e with
    | cut => exact .cut ih
    | architect a => exact .architect le_rfl ih
    | builder n => exact .builder n ih

def ResidualReads {A : Type} (r : Sum A (Script A)) (s : List Event) (x : A) :=
  match r with
  | .inl y => s = [] ∧ y = x
  | .inr p => Reads p s x

theorem branchTraceReads {A : Type} (g : ℕ → ℕ) (root : Script A) (i : ℕ)
    (s : List Event) (x : A) (h : ResidualReads ((stageTable g root i).slot i) s x) :
    Reads root (branchTrace g root i ++ s) x := by
  induction i using Nat.strong_induction_on generalizing s with
  | h i ih =>
    cases i with
    | zero => simpa [branchTrace,stageTable,ResidualReads] using h
    | succ t =>
      rw [newSlot] at h
      rw [branchTrace,List.append_assoc]
      apply ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t))
      let j := (Nat.unpair t).1
      have he := stableSlot g root (Nat.unpair_left_le t)
      cases hp : (stageTable g root j).slot j with
      | inl y =>
        have hb : stageBatch g root t = ⟨[],(stageTable g root t).bound + 1,.inl y⟩ := by
          simp [stageBatch, StageTable.batch, he.trans hp]
        rw [hb] at h ⊢
        exact h
      | inr p =>
        have hb : stageBatch g root t =
            nextBatch g ((stageTable g root t).bound+1) p ((stageTable g root t).bound+1) := by
          simp [stageBatch, StageTable.batch, he.trans hp]
        rw [hb] at h ⊢
        exact nextBatchReads _ _ _ _ _ _ h

theorem finalStageReads {A : Type} (g : ℕ → ℕ) (root : Script A) (i : ℕ)
    (x : A) (h : (stageTable g root i).slot i = .inl x) :
    Reads root (branchTrace g root i) x ∧ Room g 0 (branchTrace g root i) := by
  have hr : ResidualReads ((stageTable g root i).slot i) [] x := by
    rw [h]
    exact ⟨rfl,rfl⟩
  exact ⟨by simpa using branchTraceReads g root i [] x hr,
    (shrinksOfSublist (branchTraceSublist g root i)).room 0
      (by simpa using stageTraceRoom g root i [] trivial)⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- The suffix after a cut is a strict descendant in the inductive script.
-- This proves termination even when branching sizes have no finite bound.
theorem batchInduction {A : Type} (g : ℕ → ℕ) (P : Script A → Prop)
    (step : ∀ p, (∀ r n q, (nextBatch g r p n).result = .inr q → P q) → P p)
    (p : Script A) : P p := by
  suffices P p ∧ ∀ r n q, (nextBatch g r p n).result = .inr q → P q from this.1
  induction p with
  | done x =>
    have h (r n : ℕ) (q : Script A) (e : (nextBatch g r (.done x) n).result = .inr q) :
        P q := by cases e
    exact ⟨step _ h,h⟩
  | cut p ih =>
    have h (r n : ℕ) (q : Script A) (e : (nextBatch g r (.cut p) n).result = .inr q) :
        P q := (Sum.inr.inj e) ▸ ih.1
    exact ⟨step _ h,h⟩
  | architect t ih =>
    have h (r n : ℕ) (q : Script A) (e : (nextBatch g r (.architect t) n).result = .inr q) :
        P q := (ih r).2 r (advance n r) q e
    exact ⟨step _ h,h⟩
  | builder t ih =>
    have h (r n : ℕ) (q : Script A) (e : (nextBatch g r (.builder t) n).result = .inr q) :
        P q := (ih (g (n+1))).2 r (advance n (g (n+1))) q e
    exact ⟨step _ h,h⟩

def SlotChild (i j : ℕ) := ∃ t, j = t+1 ∧ (Nat.unpair t).1 = i

theorem finalDescendant {A : Type} (g : ℕ → ℕ) (root p : Script A) (i : ℕ)
    (hi : (stageTable g root i).slot i = .inr p) :
    ∃ j x, Relation.TransGen SlotChild i j ∧ (stageTable g root j).slot j = .inl x := by
  induction p using batchInduction g generalizing i with
  | step p ih =>
    let t := Nat.pair i 0
    have hc : SlotChild i (t+1) := ⟨t,rfl,by simp [t]⟩
    have hr := stageBatchAtPair g root i 0 p hi
    have hslot := newSlot g root t
    rw [show stageBatch g root t = _ from hr] at hslot
    cases he : (nextBatch g ((stageTable g root t).bound+1) p
        ((stageTable g root t).bound+1)).result with
    | inl x => exact ⟨t+1,x,.single hc,hslot.trans he⟩
    | inr q =>
      obtain ⟨j,x,hj,hx⟩ := ih _ _ q he _ (hslot.trans he)
      exact ⟨j,x,hj.head hc,hx⟩

theorem shrinksNumbers {s t : List Event} (h : Shrinks s t) :
    (s.filterMap Event.number).Sublist (t.filterMap Event.number) := by
  induction h with
  | nil => exact List.Sublist.slnil
  | skip e _ ih =>
    cases e with
    | cut | architect => exact ih
    | builder n => exact .cons n ih
  | cut | architect => assumption
  | builder n _ ih => exact .cons_cons n ih

theorem weaveCutFree {c b : Bool} {l r s : List Event} (h : Weave c l r s b) :
    Event.cut ∉ s := by
  induction h with
  | finishLeft h | finishRight h => exact h
  | leftMove he _ ih | rightMove he _ ih =>
    exact fun hm => (List.mem_cons.mp hm).elim (fun e => he e.symm) ih
  | leftCut | rightCut => assumption

-- Once a woven trace is identified inside the chronological record, both
-- numerical side conditions hold for that same interleaving.
theorem spacedStageWeave {A : Type} (g : ℕ → ℕ) (hg : StrictMono g) (root : Script A)
    (i : ℕ) {l r s : List Event} {b : Bool} (hw : Weave true l r s b)
    (hs : Shrinks s (stageTrace g root i)) :
    (0 :: s.filterMap Event.number).Pairwise (· < ·) ∧ Spaced g [] s := by
  have hn : (0 :: (stageTrace g root i).filterMap Event.number).Pairwise (· < ·) := by
    simpa using stageTraceIncreasing g hg root i [] (by simp)
  exact ⟨hn.sublist ((shrinksNumbers hs).cons_cons 0),
    spacedOfRoom s [] 0 (hs.room 0 (by simpa using stageTraceRoom g root i [] trivial))
      (weaveCutFree hw) (by simp) (by simp)⟩

end Erdos591Proof.HeightTwoGame
