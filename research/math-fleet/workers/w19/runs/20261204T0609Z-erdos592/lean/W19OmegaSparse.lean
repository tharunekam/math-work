/- SPDX-License-Identifier: Apache-2.0
A single full-order embedding at the first limit turns every word into a
positive-branching tree, sends its physical leaf trace into a chosen infinite
reservoir, and separates leaf supports and their first points across heights.
-/
import W19OmegaTrace
namespace W19OmegaSparse
open W19OmegaRows W19OmegaTrace Erdos591Proof Set Ordinal
noncomputable section

def scatter (f : ℕ → ℕ) (n k : ℕ) := f (Nat.pair n k)

theorem scatter_mono (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) : StrictMono (scatter f n) :=
  fun _ _ h => hf (Nat.pair_lt_pair_right n h)

theorem scatter_rows {f : ℕ → ℕ} (hf : StrictMono f) {i j k l : ℕ}
    (h : scatter f i k = scatter f j l) : i=j :=
  (Nat.pair_eq_pair.mp (hf.injective h)).1

def anchor {n : ℕ} (a : ℕ) (x : Nest ℕ n) : Nest ℕ (n+1) :=
  ⟨2,toLex (singleton a n,toLex (x,PUnit.unit))⟩

theorem anchor_mono (n a : ℕ) : StrictMono (anchor (n:=n) a) := by
  intro x y h
  exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inr
    ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inl h)⟩)⟩)

theorem anchor_proper {n a : ℕ} {x : Nest ℕ n} (h : Proper n x) : Proper (n+1) (anchor a x) :=
  ⟨by change (0:ℕ)<2; decide,singleton_proper _ _,h,True.intro⟩

theorem anchor_leaves {n a : ℕ} (x : Nest ℕ n) :
    leaves (n+1) (anchor a x)=a::leaves n x := by
  change leaves n (singleton a n) ++ (leaves n x ++ []) = _
  rw [singleton_leaves,List.append_nil,List.singleton_append]

def sparseRow (f : ℕ → ℕ) (n : ℕ) (x : Nest ℕ n) : Nest ℕ (n+1) :=
  anchor (scatter f n 0) (walk (scatter f n) n 0 (normalize n x)).2

theorem sparseRow_mono (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) : StrictMono (sparseRow f n) :=
  (anchor_mono _ _).comp ((walk_mono _ (scatter_mono _ hf _) n 0).comp (normalize_mono n))

theorem sparseRow_proper (f : ℕ → ℕ) (n : ℕ) (x : Nest ℕ n) :
    Proper (n+1) (sparseRow f n x) :=
  anchor_proper (walk_proper _ _ _ _ (normalize_proper n x))

theorem sparseRow_support (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) (x : Nest ℕ n) :
    ∃ t, leaves (n+1) (sparseRow f n x) = scatter f n 0 :: t ∧
      (scatter f n 0 :: t).Pairwise (· < ·) ∧
      ∀ y∈scatter f n 0 :: t, ∃ k, y=scatter f n k := by
  let c := scatter f n
  have hc := scatter_mono f hf n
  have I := walk_interval c hc n 0 (normalize n x)
  refine ⟨_,anchor_leaves _,List.pairwise_cons.mpr ⟨?_,I.2.1⟩,?_⟩
  · intro y hy
    obtain ⟨k,hk,_,rfl⟩ := I.2.2 y hy
    exact hc hk
  · intro y hy
    rcases List.mem_cons.mp hy with h|h
    · exact ⟨0,h⟩
    · obtain ⟨k,_,_,h⟩ := I.2.2 y h
      exact ⟨k,h⟩

abbrev sequence (x : Carrier) := leaves (height x) (ofLex x).2
abbrev wellFormed (x : Carrier) := Proper (height x) (ofLex x).2

def sparse (f : ℕ → ℕ) (x : Carrier) : Carrier :=
  row (height x+1) (sparseRow f (height x) (ofLex x).2)

theorem sparse_mono (f : ℕ → ℕ) (hf : StrictMono f) : StrictMono (sparse f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  cases h with
  | left _ _ h => exact Sigma.Lex.left _ _ (Nat.succ_lt_succ h)
  | right _ _ h => exact Sigma.Lex.right _ _ (sparseRow_mono _ hf _ h)

theorem physical_copy (H : Set ℕ) (hH : H.Infinite) :
    ∃ e : Carrier ↪o Carrier, ∃ first : ℕ → ℕ, StrictMono first ∧
      (∀ x, height (e x)=height x+1 ∧ wellFormed (e x) ∧
        ∃ t, sequence (e x)=first (height x)::t ∧ (sequence (e x)).Pairwise (· < ·) ∧
          ∀ y∈sequence (e x), y∈H) ∧
      (∀ x y, height x≠height y → ∀ a∈sequence (e x), a∉sequence (e y)) := by
  let f := Nat.nth (fun n => n∈H)
  have hf : StrictMono f := Nat.nth_strictMono hH
  have hmem (n : ℕ) : f n∈H := Nat.nth_mem_of_infinite hH n
  refine ⟨OrderEmbedding.ofStrictMono _ (sparse_mono f hf),fun n => scatter f n 0,
    fun i j h => hf (Nat.pair_lt_pair_left 0 h),?_,?_⟩
  · rintro ⟨n,x⟩
    obtain ⟨t,ht,hs,hin⟩ := sparseRow_support f hf n x
    have hsorted : (leaves (n+1) (sparseRow f n x)).Pairwise (· < ·) := ht.symm ▸ hs
    refine ⟨rfl,sparseRow_proper _ _ _,t,ht,hsorted,?_⟩
    intro y hy
    change y∈leaves (n+1) (sparseRow f n x) at hy
    obtain ⟨k,rfl⟩ := hin y (ht ▸ hy)
    exact hmem _
  · rintro ⟨i,x⟩ ⟨j,y⟩ h a ha hb
    obtain ⟨_,hx,_,hin⟩ := sparseRow_support f hf i x
    obtain ⟨_,hy,_,hjn⟩ := sparseRow_support f hf j y
    change a∈leaves (i+1) (sparseRow f i x) at ha
    change a∈leaves (j+1) (sparseRow f j y) at hb
    obtain ⟨k,hk⟩ := hin a (hx ▸ ha)
    obtain ⟨l,hl⟩ := hjn a (hy ▸ hb)
    exact h (scatter_rows hf (hk.symm.trans hl))

end
end W19OmegaSparse
