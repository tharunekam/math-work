/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart5


namespace Erdos591Proof.HeightTwoGame
open Script

theorem splitRead {A B : Type} (p : Script A) (k : A → Script B)
    {s : List Event} {y : B} (h : Reads (p.bind k) s y) :
    ∃ x u v, Reads p u x ∧ Reads (k x) v y ∧ s = u ++ v := by
  induction p generalizing s with
  | done x => exact ⟨x,[],s,.done x,h,rfl⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.architect hu,hv,rfl⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.builder hu,hv,rfl⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih h
      exact ⟨x,_,v,.cut hu,hv,rfl⟩

theorem indicesOfRead (n : ℕ) {s : List Event} {m : List ℕ}
    (h : Reads (indices n) s m) : m.length = n ∧ s = m.map Event.builder := by
  induction n generalizing s m with
  | zero => cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases h with
    | builder h =>
      obtain ⟨m,u,v,hu,hv,rfl⟩ := splitRead (indices n) _ h
      cases hv
      obtain ⟨hk,rfl⟩ := ih hu
      simp [hk]

theorem childrenOfRead {A B : Type} (child : ℕ → Script B) (val : A → B)
    (ev : ℕ → A → List Event) (P : ℕ → A → Prop)
    (decode : ∀ i s x, Reads (child i) s x → ∃ a, P i a ∧ s = ev i a ∧ x = val a)
    (n i : ℕ) {s : List Event} {x : Tuple B n} (h : Reads (children child n i) s x) :
    ∃ bs : List A, IndexedAll P i bs ∧ s = indexedMoves ev i bs ∧
      (Word.mk n x) = ⟨bs.length,makeTuple val bs⟩ := by
  induction n generalizing i s with
  | zero => cases h; exact ⟨[],trivial,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,u,v,hu,hv,rfl⟩ := splitRead (child i) _ h
    obtain ⟨a,ha,rfl,rfl⟩ := decode i _ y hu
    obtain ⟨xs,w,z,hw,hz,rfl⟩ := splitRead (children child n (i+1)) _ hv
    cases hz
    obtain ⟨bs,hbs,rfl,he⟩ := ih (i+1) hw
    let prepend (w : Word B) : Word B := ⟨w.len+1,toLex (val a,w.letters)⟩
    exact ⟨a::bs,⟨ha,hbs⟩,by simp [indexedMoves],congrArg prepend he⟩

theorem nodeOfRead {A B : Type} (child : Bool → Script B) (val : A → B)
    (ev : List ℕ → ℕ → A → List Event) (P : List ℕ → ℕ → A → Prop)
    (decode : ∀ m i s x, Reads (child (decide (i ∈ m))) s x →
      ∃ a, P m i a ∧ s = ev m i a ∧ x = val a)
    (n : ℕ) {s : List Event} {x : Word B} (h : Reads (node n child) s x) :
    ∃ m : List ℕ, ∃ bs : List A, m.length = n ∧ IndexedAll (P m) 1 bs ∧
      s = nodeMoves m bs.length (indexedMoves (ev m) 1 bs) ∧ x = ⟨bs.length,makeTuple val bs⟩ := by
  obtain ⟨m,u,v,hu,hv,rfl⟩ := splitRead (indices n) _ h
  obtain ⟨hn,rfl⟩ := indicesOfRead n hu
  cases hv with
  | @builder _ total _ _ hv =>
    obtain ⟨ys,w,z,hw,hz,rfl⟩ := splitRead (children _ total 1) _ hv
    cases hz
    obtain ⟨bs,hbs,rfl,he⟩ := childrenOfRead _ val (ev m) (P m) (decode m) total 1 hw
    have hl := congrArg Word.len he
    refine ⟨m,bs,hn,hbs,?_,he⟩
    simpa only [nodeMoves,List.append_nil] using congrArg
      (fun a => m.map Event.builder ++ Event.builder a :: indexedMoves (ev m) 1 bs) hl

theorem leafOfRead (m : List ℕ) (i : ℕ) (s : List Event) (x : ℕ)
    (h : Reads (leaf (decide (i ∈ m))) s x) :
    ∃ a : ℕ, True ∧ s = leafMoves m i a ∧ x = id a := by
  cases h with
  | builder h =>
    by_cases hm : i ∈ m
    · simp only [hm,decide_true,if_true] at h
      cases h with | cut h => cases h; exact ⟨_,trivial,by simp [leafMoves,hm],rfl⟩
    · simp only [hm,decide_false] at h
      cases h
      exact ⟨_,trivial,by simp [leafMoves,hm],rfl⟩

theorem blockOfRead (m : List ℕ) (i : ℕ) (s : List Event) (x : Word ℕ)
    (h : Reads (block (decide (i ∈ m))) s x) :
    ∃ b : MarkedBlock, (i ∈ m ↔ b.marked ≠ []) ∧ s = b.moves ∧ x = b.word := by
  by_cases hm : i ∈ m
  · simp only [hm,decide_true,block,if_true] at h
    cases h with
    | @architect _ n _ _ h =>
      obtain ⟨marks,bs,hn,_,rfl,he⟩ := nodeOfRead leaf id leafMoves
        (fun _ _ _ => True) leafOfRead (n+1) h
      have hpos : marks ≠ [] := by rintro rfl; simp at hn
      exact ⟨⟨bs,marks⟩,by simp [hm,hpos],by simp [MarkedBlock.moves,hpos,hn],he⟩
  · simp only [hm,decide_false,block] at h
    obtain ⟨marks,bs,hn,_,rfl,he⟩ := nodeOfRead leaf id leafMoves
      (fun _ _ _ => True) leafOfRead 0 h
    obtain rfl := List.length_eq_zero_iff.mp hn
    exact ⟨⟨bs,[]⟩,by simp [hm],rfl,he⟩

theorem decorationOfRead {s : List Event} {x : Tree} (h : Reads tree s x) :
    ∃ t : MarkedTree, t.consistent ∧ s = t.moves ∧ t.word = x := by
  cases h with
  | @architect _ n _ _ h =>
    obtain ⟨m,bs,hn,hbs,rfl,he⟩ := nodeOfRead block MarkedBlock.word
      (fun _ _ b => b.moves) (fun m i b => i ∈ m ↔ b.marked ≠ []) blockOfRead n h
    exact ⟨⟨bs,m⟩,hbs,by simp [MarkedTree.moves,hn],he.symm⟩

theorem finalStageDecoration (g : ℕ → ℕ) (i : ℕ) (x : Tree)
    (h : (stageTable g tree i).slot i = .inl x) :
    ∃ t : MarkedTree, t.word = x ∧ t.consistent ∧ t.moves = branchTrace g tree i ∧
      Room g 0 t.moves := by
  obtain ⟨hr,hs⟩ := finalStageReads g tree i x h
  obtain ⟨t,hc,he,hx⟩ := decorationOfRead hr
  exact ⟨t,hx,hc,he.symm,he ▸ hs⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- Each run is a maximal group of consecutive cells of one tree, after
-- ignoring stages belonging to neither tree. It ends in a switch exactly
-- when the tree has a later run of its own.
theorem movesBeforeWeave {l r s : List Event} {b : Bool} (p : List Event)
    (hn : Event.cut ∉ p) :
    (Weave true l r s b → Weave true (p ++ l) r (p ++ s) b) ∧
    (Weave false l r s b → Weave false l (p ++ r) (p ++ s) b) := by
  induction p with
  | nil => exact ⟨id,id⟩
  | cons e p ih =>
    have he : e ≠ .cut := by rintro rfl; exact hn List.mem_cons_self
    have h := ih (fun hm => hn (List.mem_cons_of_mem _ hm))
    exact ⟨fun hw => .leftMove he (h.1 hw),fun hw => .rightMove he (h.2 hw)⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Ordinal

-- A difference in the encoded word is witnessed before either suffix
-- begins. In particular unrelated later choices cannot reverse its order.
def OrderedCode {A : Type} [LT A] (code : A → List ℕ) :=
  ∀ x y, x < y → ∀ u v : List ℕ,
    List.Lex (· < ·) (code x ++ u) (code y ++ v)

theorem tupleCode {A : Type} [LinearOrder A] (code : A → List ℕ)
    (hcode : OrderedCode code) (n : ℕ) : OrderedCode (tokens code n) := by
  induction n with
  | zero =>
    intro x y h
    exact (lt_irrefl _ (Subsingleton.elim x y ▸ h)).elim
  | succ n ih =>
    rintro ⟨a,x⟩ ⟨b,y⟩ h u v
    rcases Prod.Lex.lt_iff.mp h with hab | ⟨rfl,hxy⟩
    · change List.Lex _ ((code a ++ tokens code n x) ++ u) ((code b ++ tokens code n y) ++ v)
      simpa only [List.append_assoc] using
        hcode a b hab (tokens code n x ++ u) (tokens code n y ++ v)
    · change List.Lex _ ((code a ++ tokens code n x) ++ u) ((code a ++ tokens code n y) ++ v)
      simpa only [List.append_assoc] using
        List.Lex.append_left (· < ·) (ih x y hxy u v) (code a)

theorem wordCode {A : Type} [LinearOrder A] [WellFoundedLT A] [Fact (2 ≤ typeLT A)]
    (code : A → List ℕ) (hc : OrderedCode code) :
    OrderedCode (fun x : Word A => x.len :: tokens code x.len x.letters) := by
  intro x y h u v
  rcases (Word.lt_iff x y).mp h with hl | ⟨he,hl⟩
  · exact .rel hl
  · rcases x with ⟨n,x⟩
    rcases y with ⟨m,y⟩
    cases he
    exact .cons (tupleCode code hc n x y hl u v)

theorem transcriptStrictMono : StrictMono transcript := by
  have hleaf : OrderedCode (fun x : ℕ => [x]) := fun _ _ h _ _ => .rel h
  have hc := wordCode blockTokens (wordCode _ hleaf)
  intro x y hxy
  change List.Lex (· < ·) (transcript x) (transcript y)
  simpa only [List.append_nil,transcript] using hc x y hxy [] []

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem activeSorted (i : ℕ) (bs : List MarkedBlock) :
    (activeBlocks i bs).Pairwise (· < ·) := by
  induction bs generalizing i with
  | nil => exact .nil
  | cons b bs ih =>
    rw [activeBlocks]
    split
    · exact ih _
    · exact List.pairwise_cons.mpr ⟨activeLower _ _,ih _⟩

theorem activeMem (m : List ℕ) (i j : ℕ) (bs : List MarkedBlock)
    (hc : IndexedAll (fun k (b : MarkedBlock) => k ∈ m ↔ b.marked ≠ []) i bs) :
    j ∈ activeBlocks i bs ↔ i ≤ j ∧ j < i + bs.length ∧ j ∈ m := by
  induction bs generalizing i with
  | nil => simp [activeBlocks]; omega
  | cons b bs ih =>
    obtain ⟨hi,ht⟩ := hc
    rw [activeBlocks]
    by_cases he : b.marked = []
    · rw [if_pos he,ih _ ht,List.length_cons]
      have hni : i ∉ m := fun h => (hi.mp h) he
      by_cases hj : j = i
      · subst j
        simp [hni]
      · by_cases hmj : j ∈ m <;> (simp [hmj]; all_goals omega)
    · rw [if_neg he,List.mem_cons,ih _ ht,List.length_cons]
      have hmi : i ∈ m := hi.mpr he
      by_cases hj : j = i
      · subst j
        simp [hmi]
      · by_cases hmj : j ∈ m <;> (simp [hmj,hj]; all_goals omega)

theorem markedTreeCanonical (t : MarkedTree) (hc : t.consistent)
    (hs : (0 :: t.moves.filterMap Event.number).Pairwise (· < ·)) :
    decorate t.blocks = t := by
  rw [MarkedTree.builderMoves] at hs
  obtain ⟨hpos,hrest⟩ := List.pairwise_cons.mp hs
  obtain ⟨hm,_,hcross⟩ := List.pairwise_append.mp hrest
  have he : activeBlocks 1 t.blocks = t.marked := by
    apply (activeSorted _ _).eq_of_mem_iff hm
    intro j
    rw [activeMem t.marked 1 j t.blocks hc]
    refine ⟨fun h => h.2.2,fun hj => ⟨?_,?_,hj⟩⟩
    · exact hpos _ (List.mem_append_left _ hj)
    · have hlt := hcross j hj t.blocks.length List.mem_cons_self
      omega
  cases t
  exact congrArg _ he

theorem finalCanonicalDecoration (g : ℕ → ℕ) (hg : StrictMono g) (i : ℕ) (x : Tree)
    (h : (stageTable g Script.tree i).slot i = .inl x) :
    ∃ bs : List MarkedBlock, (decorate bs).word = x ∧
      (decorate bs).moves = branchTrace g Script.tree i ∧ Room g 0 (decorate bs).moves := by
  obtain ⟨t,hx,hc,he,hr⟩ := finalStageDecoration g i x h
  have hs := stageTraceIncreasing g hg Script.tree i [] (by simp)
  rw [List.append_nil] at hs
  have ht := hs.sublist ((shrinksNumbers (shrinksOfSublist
    (branchTraceSublist g Script.tree i))).cons_cons 0)
  rw [← he] at ht
  exact ⟨t.blocks,by rwa [markedTreeCanonical t hc ht],
    by rwa [markedTreeCanonical t hc ht],by rwa [markedTreeCanonical t hc ht]⟩

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- A switch is named by the Builder value of the leaf immediately before
-- it. Suppressing a switch preserves the leaf, including its value.
inductive LeafMask (keep : ℕ → Bool) : List Event → List Event → Prop
  | nil : LeafMask keep [] []
  | dropBuilder {s t} (x : ℕ) : LeafMask keep s t → LeafMask keep s (.builder x :: t)
  | dropArchitect {s t} (n : ℕ) : LeafMask keep s t → LeafMask keep s (.architect n :: t)
  | builder {s t} (x : ℕ) : LeafMask keep s t →
      LeafMask keep (.builder x :: s) (.builder x :: t)
  | architect {s t a b} : a ≤ b → LeafMask keep s t →
      LeafMask keep (.architect a :: s) (.architect b :: t)
  | leaf {s t} (x : ℕ) : LeafMask keep s t →
      LeafMask keep (.builder x :: (if keep x then [.cut] else []) ++ s)
        (.builder x :: .cut :: t)

theorem LeafMask.append {k : ℕ → Bool} {s t u v : List Event}
    (h : LeafMask k s t) (hr : LeafMask k u v) : LeafMask k (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact hr
  | dropBuilder x _ ih => exact .dropBuilder x ih
  | dropArchitect n _ ih => exact .dropArchitect n ih
  | builder x _ ih => exact .builder x ih
  | architect hab _ ih => exact .architect hab ih
  | leaf x _ ih => simpa only [List.cons_append,List.append_assoc] using LeafMask.leaf x ih

theorem LeafMask.shrinks {k : ℕ → Bool} {s t : List Event} (h : LeafMask k s t) :
    Shrinks s t := by
  induction h with
  | nil => exact .nil
  | dropBuilder x _ ih => exact .skip (.builder x) ih
  | dropArchitect n _ ih => exact .skip (.architect n) ih
  | builder x _ ih => exact .builder x ih
  | architect hab _ ih => exact .architect hab ih
  | leaf x _ ih =>
    cases hk : k x
    · exact .builder x (.skip .cut ih)
    · exact .builder x (.cut ih)

theorem maskIndices (k : ℕ → Bool) {m n : List ℕ} (h : m.Sublist n) :
    LeafMask k (m.map Event.builder) (n.map Event.builder) := by
  induction h with
  | slnil => exact .nil
  | cons x _ ih => exact .dropBuilder x ih
  | cons_cons x _ ih => exact .builder x ih

theorem maskLeaves (k f : ℕ → Bool) (m : List ℕ) (i : ℕ) (xs : List ℕ)
    (hf : IndexedAll (fun j x => f j = k x) i xs) :
    LeafMask k (indexedMoves (leafMoves (m.filter f)) i xs) (indexedMoves (leafMoves m) i xs) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := hf
    apply LeafMask.append _ (ih _ ht)
    by_cases hm : i ∈ m
    · simpa [leafMoves,hm,he] using (LeafMask.leaf x (LeafMask.nil (keep := k)))
    · simpa [leafMoves,hm] using (LeafMask.builder x (LeafMask.nil (keep := k)))

theorem maskBlock (k f : ℕ → Bool) (b : MarkedBlock)
    (hf : IndexedAll (fun j x => f j = k x) 1 b.leaves) :
    LeafMask k ({b with marked := b.marked.filter f} : MarkedBlock).moves b.moves := by
  have hm : (b.marked.filter f).Sublist b.marked := List.filter_sublist
  have hs := (maskIndices k hm).append
    (LeafMask.builder b.leaves.length (maskLeaves k f b.marked 1 b.leaves hf))
  by_cases he : b.marked = []
  · simpa [MarkedBlock.moves,nodeMoves,he] using hs
  · by_cases hc : b.marked.filter f = []
    · simp only [MarkedBlock.moves,if_pos hc,if_neg he]
      exact .dropArchitect _ hs
    · simp only [MarkedBlock.moves,if_neg hc,if_neg he]
      exact .architect (Nat.sub_le_sub_right hm.length_le _) hs

theorem maskBlocks (k : ℕ → Bool) (fs : ℕ → ℕ → Bool) (i j : ℕ)
    (bs : List MarkedBlock)
    (hf : IndexedAll (fun a (b : MarkedBlock) =>
      IndexedAll (fun v x => fs a v = k x) 1 b.leaves) i bs) :
    LeafMask k (indexedMoves (fun _ b => b.moves) j (pruneBlocks fs i bs))
      (indexedMoves (fun _ b => b.moves) j bs) := by
  induction bs generalizing i j with
  | nil => exact .nil
  | cons b bs ih => exact (maskBlock k (fs i) b hf.1).append (ih _ _ hf.2)

theorem indexedLookup {A : Type} (a : A) (i : ℕ) (xs : List A) :
    IndexedAll (fun j x => xs[j-i]?.getD a = x) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simp,?_⟩
    apply indexedChange _ _ (ih (i+1))
    intro j hj y hy
    simpa [show j-i = (j-(i+1))+1 by omega] using hy

theorem coarsenByLeafValue (k : ℕ → Bool) (bs : List MarkedBlock) :
    ∃ t : MarkedTree, t.word = (decorate bs).word ∧ t.consistent ∧
      LeafMask k t.moves (decorate bs).moves := by
  let bsAt (i : ℕ) := bs[i-1]?.getD ⟨[],[]⟩
  let fs (i j : ℕ) := k ((bsAt i).leaves[j-1]?.getD 0)
  have hf : IndexedAll (fun a (b : MarkedBlock) =>
      IndexedAll (fun v x => fs a v = k x) 1 b.leaves) 1 bs := by
    apply indexedChange _ _ (indexedLookup ⟨[],[]⟩ 1 bs)
    intro i _ b hb
    apply indexedChange _ _ (indexedLookup 0 1 b.leaves)
    intro j _ x hx
    change k ((bsAt i).leaves[j-1]?.getD 0) = k x
    change bsAt i = b at hb
    rw [hb,hx]
  refine ⟨decorate (pruneBlocks fs 1 bs),pruneWord _ _ _,consistentActive _ _,?_⟩
  have hm := pruneActive fs 1 bs
  simp only [MarkedTree.moves,decorate,pruneLength]
  exact .architect hm.length_le ((maskIndices k hm).append
    (.builder _ (maskBlocks k fs 1 1 bs hf)))

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

theorem branchExtends {A : Type} (g : ℕ → ℕ) (root : Script A) {i j : ℕ}
    (h : Relation.TransGen SlotChild i j) :
    ∃ u, branchTrace g root j = branchTrace g root i ++ u := by
  have one {a b : ℕ} (hc : SlotChild a b) :
      ∃ u, branchTrace g root b = branchTrace g root a ++ u := by
    obtain ⟨t,rfl,rfl⟩ := hc
    exact ⟨_,by rw [branchTrace]⟩
  induction h with
  | single h => exact one h
  | tail _ h ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := one h
    exact ⟨u ++ v,by rw [hv,hu,List.append_assoc]⟩

theorem activeLength (i : ℕ) (bs : List MarkedBlock) :
    (activeBlocks i bs).length ≤ bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [activeBlocks]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

def stagedWords (g : ℕ → ℕ) : Set Tree :=
  {x | ∃ j, (stageTable g Script.tree j).slot j = .inl x}

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame
open Script

-- The three projected histories may use different actions at the same
-- vertex. Each history is checked from just after its fixed opening move.
end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- Erase the numerical labels to read the remaining marked-block and
-- marked-leaf counts directly from a completed branch.
def control : Event → Bool
  | .builder _ => false
  | _ => true

theorem controlNode (m : List ℕ) (n : ℕ) (body : List Event) :
    (nodeMoves m n body).filter control = body.filter control := by
  induction m with
  | nil => simp [nodeMoves,control]
  | cons x xs ih => exact ih

theorem controlLeaves (m : List ℕ) (i : ℕ) (xs : List ℕ) :
    (indexedMoves (leafMoves m) i xs).filter control = List.replicate
      (((List.range' i xs.length).filter (fun j => decide (j ∈ m))).length) .cut := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : i ∈ m <;> simp [indexedMoves,leafMoves,h,control,List.filter_cons,List.range'_succ,ih,List.replicate_succ]

theorem controlBlock (b : MarkedBlock)
    (h : (0 :: b.numbers).Pairwise (· < ·)) :
    b.moves.filter control = if b.marked = [] then [] else
      .architect (b.marked.length-1) :: List.replicate b.marked.length .cut := by
  obtain ⟨hpos,hrest⟩ := List.pairwise_cons.mp h
  obtain ⟨hs,_,hcross⟩ := List.pairwise_append.mp hrest
  let ms := (List.range' 1 b.leaves.length).filter (fun j => decide (j ∈ b.marked))
  have eq : ms = b.marked := by
    have hms : ms.Pairwise (· < ·) := (List.pairwise_lt_range' _ (by decide : 0 < 1)).sublist List.filter_sublist
    apply hms.eq_of_mem_iff hs
    intro j
    simp only [ms,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hj
    have hpos' := hpos j (List.mem_append_left _ hj)
    have hlt := hcross j hj b.leaves.length List.mem_cons_self
    exact List.mem_range'.mpr ⟨j-1,by omega,by simp; omega⟩
  have hl := controlLeaves b.marked 1 b.leaves
  change _ = List.replicate ms.length Event.cut at hl
  rw [eq] at hl
  by_cases he : b.marked = []
  · simpa only [MarkedBlock.moves,if_pos he,controlNode,he,ite_true,List.length_nil,List.replicate_zero]
      using hl
  · simp [MarkedBlock.moves,he,List.filter_cons,control,controlNode,hl]

def degrees : List MarkedBlock → List ℕ
  | [] => []
  | b :: bs => if b.marked = [] then degrees bs else b.marked.length :: degrees bs

theorem degreesLength (i : ℕ) (bs : List MarkedBlock) :
    (degrees bs).length = (activeBlocks i bs).length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    by_cases he : b.marked = [] <;> simpa [degrees,activeBlocks,he] using ih (i+1)

theorem positiveDegrees (bs : List MarkedBlock) :
    ∀ d ∈ degrees bs, 0 < d := by
  induction bs with
  | nil => simp [degrees]
  | cons b bs ih =>
    by_cases he : b.marked = []
    · simpa [degrees,he] using ih
    · simpa [degrees,he,List.length_pos_iff] using And.intro
        (List.length_pos_iff.mpr he) ih

theorem controlBlocks (bs : List MarkedBlock) (i : ℕ)
    (h : (0 :: bs.flatMap MarkedBlock.numbers).Pairwise (· < ·)) :
    (indexedMoves (fun _ b => b.moves) i bs).filter control =
      (degrees bs).flatMap (fun n => .architect (n-1) :: List.replicate n .cut) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    have h₁ : (0 :: b.numbers).Pairwise (· < ·) :=
      h.sublist ((List.sublist_append_left _ _).cons_cons 0)
    have h₂ : (0 :: bs.flatMap MarkedBlock.numbers).Pairwise (· < ·) :=
      h.sublist ((List.sublist_append_right _ _).cons_cons 0)
    by_cases he : b.marked = [] <;>
      simp [indexedMoves,List.filter_append,controlBlock b h₁,he,degrees,ih _ h₂]

theorem finalStageShape (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Tree)
    (h : (stageTable g Script.tree j).slot j = .inl x) :
    ∃ ds : List ℕ, (∀ n ∈ ds, 0 < n) ∧ ds.length ≤ x.len ∧
      (branchTrace g Script.tree j).filter (fun e => e.number.isNone) =
        .architect ds.length :: ds.flatMap (fun n => .architect (n-1) :: List.replicate n .cut) := by
  obtain ⟨bs,hx,he,_⟩ := finalCanonicalDecoration g hg j x h
  have hn := stageTraceIncreasing g hg Script.tree j [] (by simp)
  rw [List.append_nil] at hn
  have ht := hn.sublist ((shrinksNumbers (shrinksOfSublist (branchTraceSublist g Script.tree j))).cons_cons 0)
  rw [← he,MarkedTree.builderMoves] at ht
  have hbs : (0 :: bs.flatMap MarkedBlock.numbers).Pairwise (· < ·) :=
    ht.sublist (((List.Sublist.refl _).cons bs.length).trans
      (List.sublist_append_right _ _) |>.cons_cons 0)
  refine ⟨degrees bs,positiveDegrees bs,?_,?_⟩
  · rw [← hx,degreesLength 1 bs]
    exact activeLength 1 bs
  · have hcontrol : (fun e : Event => e.number.isNone) = control := by funext e; cases e <;> rfl
    rw [← he,hcontrol,degreesLength 1 bs]
    simp [MarkedTree.moves,decorate,List.filter_cons,control,controlNode,controlBlocks bs 1 hbs]

end Erdos591Proof.HeightTwoGame

namespace Erdos591Proof.HeightTwoGame

-- The indices announced before an arity describe a decoration. Erasing
-- them recovers the root arity, block arities and actual leaf values.
def readWordLabels (root : Bool) (skip : ℕ) : List Event → List ℕ
  | [] => []
  | .cut :: s => readWordLabels false 0 s
  | .architect n :: s => readWordLabels false (if root then n else n+1) s
  | .builder n :: s =>
    match skip with
    | 0 => n :: readWordLabels false 0 s
    | k+1 => readWordLabels false k s

theorem readIndexLabels (m : List ℕ) (s : List Event) :
    readWordLabels false m.length (m.map Event.builder ++ s) = readWordLabels false 0 s := by
  induction m with
  | nil => rfl
  | cons x xs ih => exact ih

theorem readLeafLabels (m : List ℕ) (i : ℕ) (xs : List ℕ) (s : List Event) :
    readWordLabels false 0 (indexedMoves (leafMoves m) i xs ++ s) =
      tokens (fun x => [x]) xs.length (makeTuple id xs) ++ readWordLabels false 0 s := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases hm : i ∈ m <;> simpa [indexedMoves,leafMoves,hm,readWordLabels,tokens,makeTuple]
      using congrArg (List.cons x) (ih (i+1))

theorem readBlockLabels (b : MarkedBlock) (s : List Event) :
    readWordLabels false 0 (b.moves ++ s) = blockTokens b.word ++ readWordLabels false 0 s := by
  have body : readWordLabels false b.marked.length
      (nodeMoves b.marked b.leaves.length (indexedMoves (leafMoves b.marked) 1 b.leaves) ++ s) =
      blockTokens b.word ++ readWordLabels false 0 s := by
    simp only [nodeMoves,List.append_assoc,readIndexLabels,List.cons_append,readWordLabels,
      blockTokens,MarkedBlock.word,readLeafLabels]
  by_cases hm : b.marked = []
  · simpa [MarkedBlock.moves,hm] using body
  · have hl : b.marked.length-1+1 = b.marked.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hm)
    simpa [MarkedBlock.moves,hm,readWordLabels,hl] using body

theorem readBlocksLabels (bs : List MarkedBlock) (i : ℕ) (s : List Event) :
    readWordLabels false 0 (indexedMoves (fun _ b => b.moves) i bs ++ s) =
      tokens blockTokens bs.length (makeTuple MarkedBlock.word bs) ++ readWordLabels false 0 s := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [indexedMoves,List.append_assoc,readBlockLabels,ih,tokens,makeTuple]

theorem readTranscript {s : List Event} {x : Tree} (h : Reads Script.tree s x) :
    readWordLabels true 0 s = transcript x := by
  obtain ⟨t,_,rfl,rfl⟩ := decorationOfRead h
  have ht := readBlocksLabels t.blocks 1 []
  simp only [List.append_nil,readWordLabels] at ht
  simp [MarkedTree.moves,MarkedTree.word,readWordLabels,nodeMoves,readIndexLabels,ht,transcript]

theorem decodeAcrossCut (p s : List Event) (root : Bool) (skip : ℕ) :
    readWordLabels root skip (p ++ .cut :: s) =
      readWordLabels root skip (p ++ [.cut]) ++ readWordLabels false 0 s := by
  induction p generalizing root skip with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | cut | architect => exact ih _ _
    | builder n =>
      cases skip with
      | zero => exact congrArg (List.cons n) (ih false 0)
      | succ => exact ih _ _

theorem orderAfterCut {x y : Tree} {p s t : List Event} {a b : ℕ} (hab : a < b)
    (hx : Reads Script.tree (p ++ .cut :: .builder a :: s) x)
    (hy : Reads Script.tree (p ++ .cut :: .builder b :: t) y) : x < y := by
  apply transcriptStrictMono.lt_iff_lt.mp
  rw [← readTranscript hx,← readTranscript hy,decodeAcrossCut p (.builder a :: s),decodeAcrossCut p (.builder b :: t)]
  exact List.Lex.append_left _ (List.Lex.rel hab) _

end Erdos591Proof.HeightTwoGame
