import CappedSidonDifferences
import Mathlib.Data.Nat.Nth
import W69Density

namespace SparseDifferenceCase

open ConcreteSidonBlocks RankPrefixStabilization
open Set Filter

/-- Erdős 1191(i), with its registered counting convention and ENNReal lower
limit, for infinite Sidon sets whose represented positive differences have
lower density zero. The sparse-difference hypothesis is in integer form. -/
theorem liminf_zero_of_sparse_differences (A : Set ℕ) (hinf : A.Infinite) (sid : IsSidon A)
    (sparse : ∀ C N : ℕ, ∃ W ≥ N, C * diffCard A W < W) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x:ℝ)^(1/2:ℝ) * Real.log x^(1/2:ℝ))) atTop = 0 := by
  let a := Nat.nth (fun n => n ∈ A)
  have ha : StrictMono a := Nat.nth_strictMono (p := fun n => n ∈ A) hinf
  have hRange : range a = A := Nat.range_nth_of_infinite (p := fun n => n ∈ A) hinf
  have hs : IsSidon (range a) := hRange.symm ▸ sid
  have unique : ∀ i j u v, a i + a j = a u + a v →
      (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
    intro i j u v h
    rcases hs _ ⟨i,rfl⟩ _ ⟨u,rfl⟩ _ ⟨j,rfl⟩ _ ⟨v,rfl⟩ h with q | q
    · exact Or.inl ⟨ha.injective q.1,ha.injective q.2⟩
    · exact Or.inr ⟨ha.injective q.1,ha.injective q.2⟩
  rw [← hRange]
  apply W69Density.liminf_zero_of_escaping_dyadic_marks a ha
  intro d N _
  by_contra! hfail
  let D := max d (a (2^N))
  have hi : InfiniteRuler D a := by
    refine ⟨ha,unique,?_⟩
    intro k
    unfold cap
    by_cases hk : N ≤ k
    · have hb := hfail k hk
      have hp : ((2:ℕ)^k)^2 = 4^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [hp] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_succ k)))
    · have hn : k ≤ N := Nat.le_of_not_ge hk
      have hv : a (2^k) ≤ D := (ha.monotone (Nat.pow_le_pow_right (by decide) hn)).trans (Nat.le_max_right _ _)
      have h₁ : D ≤ D*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
      have h₂ : D*(k+1) ≤ D*(k+1)*4^k := Nat.le_mul_of_pos_right _ (by positivity)
      exact hv.trans (h₁.trans h₂)
  exact CappedSidonDifferences.sparse_differences_exclude_cap D a
    (fun N => hRange.symm ▸ sparse (1536*(D+1)) N) hi

end SparseDifferenceCase
