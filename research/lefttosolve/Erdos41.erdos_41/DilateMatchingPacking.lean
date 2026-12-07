module

public import IntervalPacking

@[expose] public section

namespace Erdos41.DilateMatchingPacking

/-- Sources for which one of the next j permutation edges was inserted
artificially when completing a finite partial bijection. -/
def spoiled {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (bad : Finset α) :
    ℕ → Finset α
  | 0 => ∅
  | j+1 => bad ∪ (spoiled τ bad j).map τ.symm.toEmbedding

theorem spoiled_card {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (bad : Finset α)
    (j : ℕ) : (spoiled τ bad j).card ≤ j*bad.card := by
  induction j with
  | zero => simp [spoiled]
  | succ j ih =>
    have h := Finset.card_union_le bad ((spoiled τ bad j).map τ.symm.toEmbedding)
    simp only [Finset.card_map] at h
    simp only [spoiled,Nat.succ_mul]
    omega

private theorem next {α : Type*} [DecidableEq α] {τ : Equiv.Perm α} {bad : Finset α}
    {x : α} {j : ℕ} (hx : x ∉ spoiled τ bad (j+1)) :
    x ∉ bad ∧ τ x ∉ spoiled τ bad j := by
  simpa [spoiled,Finset.mem_map_equiv] using hx

/-- Numerator of the surviving source diameter after j steps. -/
def width (p q V W : ℕ) : ℕ → ℕ
  | 0 => V
  | j+1 => q*width p q V W j+p^j*W

theorem source_span {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (bad : Finset α)
    (f : α → ℕ) (p q V W : ℕ)
    (diam : ∀ x y, (f x : ℤ)-f y ≤ V)
    (edge : ∀ x y, x ∉ bad → y ∉ bad →
      (p : ℤ)*((f x : ℤ)-f y) ≤ (q : ℤ)*((f (τ x) : ℤ)-f (τ y))+W)
    (j : ℕ) (x y : α) (hx : x ∉ spoiled τ bad j) (hy : y ∉ spoiled τ bad j) :
    (p : ℤ)^j*((f x : ℤ)-f y) ≤ width p q V W j := by
  induction j generalizing x y with
  | zero => simpa [width] using diam x y
  | succ j ih =>
    obtain ⟨xb,xt⟩ := next hx
    obtain ⟨yb,yt⟩ := next hy
    have e := edge x y xb yb
    have s := ih (τ x) (τ y) xt yt
    calc
      (p : ℤ)^(j+1)*((f x : ℤ)-f y) =
          (p : ℤ)^j*((p : ℤ)*((f x : ℤ)-f y)) := by ring
      _ ≤ (p : ℤ)^j*((q : ℤ)*((f (τ x) : ℤ)-f (τ y))+W) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = (q : ℤ)*((p : ℤ)^j*((f (τ x) : ℤ)-f (τ y)))+(p : ℤ)^j*W := by ring
      _ ≤ (q : ℤ)*(width p q V W j)+(p : ℤ)^j*W :=
          add_le_add (mul_le_mul_of_nonneg_left s (by positivity)) (le_refl _)
      _ = (width p q V W (j+1) : ℤ) := by simp [width]

/-- Finite signed B₃ packing in the common interval reached by j genuine
dilate edges. The physical interval may be located anywhere. -/
theorem cubic {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α)
    (bad : Finset α) (f : α → ℕ) (injective : Function.Injective f)
    {A : Set ℕ} (ordinary : NtupleCondition A 3) (sites : ∀ x, f x ∈ A)
    (p q V W j : ℕ) (diam : ∀ x y, (f x : ℤ)-f y ≤ V)
    (edge : ∀ x y, x ∉ bad → y ∉ bad →
      (p : ℤ)*((f x : ℤ)-f y) ≤ (q : ℤ)*((f (τ x) : ℤ)-f (τ y))+W) :
    ∃ k H : ℕ, Fintype.card α ≤ k+j*bad.card ∧ k+k*k.choose 2 ≤ 3*H+1 ∧
      p^j*H ≤ width p q V W j := by
  classical
  let live := (Finset.univ : Finset α) \ spoiled τ bad j
  let S := live.image f
  have hc : S.card=live.card := Finset.card_image_of_injective _ injective
  have all := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (spoiled τ bad j))
  have count : live.card+(spoiled τ bad j).card=Fintype.card α := by
    simpa only [live,Finset.card_univ] using all
  have keep := spoiled_card τ bad j
  by_cases nonempty : S.Nonempty
  · let lo := S.min' nonempty
    let hi := S.max' nonempty
    have low : lo ∈ S := Finset.min'_mem S nonempty
    have high : hi ∈ S := Finset.max'_mem S nonempty
    have le : lo≤hi := Finset.min'_le_max' S nonempty
    have support (z : ℕ) (hz : z ∈ S) : z ∈ A ∧ lo≤z ∧ z≤lo+(hi-lo) := by
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      have h1 : lo≤f a := Finset.min'_le S _ hz
      have h2 : f a≤hi := Finset.le_max' S _ hz
      exact ⟨sites a,h1,by omega⟩
    have counted := IntervalPacking.signed_interval_packing ordinary S lo (hi-lo) support
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp high
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp low
    have dx := (Finset.mem_sdiff.mp hx).2
    have dy := (Finset.mem_sdiff.mp hy).2
    have span := source_span τ bad f p q V W diam edge j x y dx dy
    rw [ex,ey] at span
    refine ⟨S.card,hi-lo,by omega,counted,?_⟩
    exact_mod_cast (show (p : ℤ)^j*((hi-lo : ℕ) : ℤ) ≤ width p q V W j from by
      simpa only [Nat.cast_sub le] using span)
  · have hzero : S.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp nonempty)
    exact ⟨0,0,by omega,by simp,by simp⟩

end Erdos41.DilateMatchingPacking

#print axioms Erdos41.DilateMatchingPacking.spoiled_card
#print axioms Erdos41.DilateMatchingPacking.source_span
#print axioms Erdos41.DilateMatchingPacking.cubic
