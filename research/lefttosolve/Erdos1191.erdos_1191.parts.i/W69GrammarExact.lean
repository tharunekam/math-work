import Mathlib

/-! # Exact finite population of the cubic context-free Sidon language -/

namespace W69Grammar

open Finset

private theorem hockey (n k : ℕ) :
    (∑ j ∈ range n, j.choose k) = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    exact Nat.add_comm _ _

/-- Enumeration by the three separator positions in a weak composition with a slack part. -/
theorem parameter_count (t : ℕ) :
    ∃ F : Finset (ℕ × ℕ × ℕ), F.card = (t+3).choose 3 ∧
      ∀ a b c, (a,b,c) ∈ F ↔ a+b+c ≤ t := by
  let P : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (range (t+3)).sigma fun k => (range k).sigma fun j => range j
  let f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ :=
    fun z => (z.2.2, z.2.1-z.2.2-1, z.1-z.2.1-1)
  have memP (k j i : ℕ) :
      (⟨k,⟨j,i⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ P ↔ k < t+3 ∧ j < k ∧ i < j := by
    simp [P]
  have injective : Set.InjOn f P := by
    rintro ⟨k,j,i⟩ hx ⟨l,s,r⟩ hy he
    obtain ⟨_,hjk,hij⟩ := (memP _ _ _).mp hx
    obtain ⟨_,hsl,hrs⟩ := (memP _ _ _).mp hy
    have eq : (i,j-i-1,k-j-1) = (r,s-r-1,l-s-1) := he
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,he₁,he₂⟩ := eq
    obtain rfl : j = s := by omega
    obtain rfl : k = l := by omega
    rfl
  refine ⟨P.image f, ?_, ?_⟩
  · rw [card_image_of_injOn injective]
    simp only [P,card_sigma,card_range]
    have pair_count (k : ℕ) : (∑ j ∈ range k, j) = k.choose 2 := by
      simpa using hockey k 1
    simp only [pair_count]
    exact hockey (t+3) 2
  · intro a b c
    constructor
    · intro hw
      obtain ⟨⟨k,j,i⟩,hp,he⟩ := mem_image.mp hw
      obtain ⟨hk,hj,hi⟩ := (memP _ _ _).mp hp
      change (i,j-i-1,k-j-1) = (a,b,c) at he
      simp only [Prod.mk.injEq] at he
      omega
    · intro h
      apply mem_image.mpr
      refine ⟨⟨a+b+c+2,⟨a+b+1,a⟩⟩,(memP _ _ _).mpr (by omega),?_⟩
      change (a,a+b+1-a-1,a+b+c+2-(a+b+1)-1) = (a,b,c)
      have e₁ : a+b+1-a-1 = b := by omega
      have e₂ : a+b+c+2-(a+b+1)-1 = c := by omega
      rw [e₁,e₂]

end W69Grammar
