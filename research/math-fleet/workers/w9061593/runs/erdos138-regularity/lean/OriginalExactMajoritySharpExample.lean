import OriginalMajorityBiaffinePropagation

namespace E138Regularity.Higher.Majority
open Finset

/-- Two opposite rectangular blocks, with one extra matching at the
diagonal, supply the finite sharp example for strict-majority recovery. -/
def oppositeBlocksDiag {K : Type*} (A : Set K) (x y : K) : Prop :=
  (x∈A ∧ y∉A) ∨ (x∉A ∧ y∈A) ∨ x=y

noncomputable def oppositeBlockValue {K : Type*} [Field K] (A : Set K) (x y : K) : K := by
  classical exact if x∈A then 0 else x-y

theorem opposite_block_row_affine {K : Type*} [Field K] (A : Set K) (x : K) :
    ∃ r : K×K, ∀ y, oppositeBlockValue A x y=line r y := by
  classical
  by_cases h : x∈A
  · exact ⟨(0,0),fun y => by simp [oppositeBlockValue,h,line]⟩
  · exact ⟨(x,-1),fun y => by simp [oppositeBlockValue,h,line,sub_eq_add_neg]⟩

theorem opposite_block_column_affine {K : Type*} [Field K] (A : Set K) (y : K) :
    ∃ c : K×K, ∀ x, oppositeBlocksDiag A x y → oppositeBlockValue A x y=line c x := by
  classical
  by_cases hy : y∈A
  · refine ⟨(-y,1),?_⟩
    intro x mark
    rcases mark with h | h | rfl
    · exact (h.2 hy).elim
    · simp [oppositeBlockValue,h.1,line,sub_eq_add_neg,add_comm]
    · simp [oppositeBlockValue,hy,line]
  · refine ⟨(0,0),?_⟩
    intro x mark
    rcases mark with h | h | rfl
    · simp [oppositeBlockValue,h.1,line]
    · exact (hy h.2).elim
    · simp [oppositeBlockValue,hy,line]

/-- For either parity, adding the genuine diagonal site leaves every
occupied row with at least the first integer strictly above one half. -/
theorem opposite_block_row_size {K : Type*} [DecidableEq K] (Q A : Finset K) (x : K)
    (sub : A⊆Q) (half : A.card=Q.card/2) :
    Q.card/2+1 ≤ (if x∈A then insert x (Q\A) else insert x A).card := by
  classical
  by_cases hx : x∈A
  · rw [if_pos hx,card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hx),card_sdiff_of_subset sub,half]
    omega
  · rw [if_neg hx,card_insert_of_notMem hx,half]

/-- No physical biaffine field polynomial agrees with these actual values
on both opposite blocks and the genuine diagonal. -/
theorem opposite_blocks_no_global_biaffinity {K : Type*} [Field K] (A : Set K)
    (x₀ x₁ y₀ y₁ : K) (hx₀ : x₀∈A) (hx₁ : x₁∈A)
    (hy₀ : y₀∉A) (hy₁ : y₁∉A) (dx : x₀≠x₁) (dy : y₀≠y₁) :
    ¬∃ a b c d : K, ∀ x y, oppositeBlocksDiag A x y →
      oppositeBlockValue A x y=a+b*x+c*y+d*x*y := by
  classical
  rintro ⟨a,b,c,d,all⟩
  have zero (u v : K) (hu : u∈A) (hv : v∉A) : a+b*u+c*v+d*u*v=0 := by
    simpa only [oppositeBlockValue,if_pos hu] using (all u v (Or.inl ⟨hu,hv⟩)).symm
  have rowZero (u : K) (hu : u∈A) : (a+b*u,c+d*u)=(0,0) := by
    apply line_eq_of_two _ _ dy
    · dsimp [line]
      linear_combination zero u y₀ hu hy₀
    · dsimp [line]
      linear_combination zero u y₁ hu hy₁
  have intercepts : (a,b)=(0,0) := by
    apply line_eq_of_two _ _ dx
    · simpa [line,mul_comm] using congrArg Prod.fst (rowZero x₀ hx₀)
    · simpa [line,mul_comm] using congrArg Prod.fst (rowZero x₁ hx₁)
  have slopes : (c,d)=(0,0) := by
    apply line_eq_of_two _ _ dx
    · simpa [line,mul_comm] using congrArg Prod.snd (rowZero x₀ hx₀)
    · simpa [line,mul_comm] using congrArg Prod.snd (rowZero x₁ hx₁)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj intercepts
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj slopes
  have contrary : y₀-x₀=0 := by
    simpa [oppositeBlockValue,hy₀] using all y₀ x₀ (Or.inr (Or.inl ⟨hy₀,hx₀⟩))
  exact hy₀ ((sub_eq_zero.mp contrary).symm ▸ hx₀)

end E138Regularity.Higher.Majority
