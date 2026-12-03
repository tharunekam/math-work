import DyadicStep
import Mathlib.Logic.Equiv.Fin.Basic

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

def Bits : ℕ → Type
  | 0 => Fin 1
  | m+1 => Bits m ⊕ Bits m

instance bitsFintype : (m : ℕ) → Fintype (Bits m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m+1 => by
    letI := bitsFintype m
    exact inferInstanceAs (Fintype (Bits m ⊕ Bits m))

instance bitsDecidableEq : (m : ℕ) → DecidableEq (Bits m)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | m+1 => by
    letI := bitsDecidableEq m
    exact inferInstanceAs (DecidableEq (Bits m ⊕ Bits m))

def encode : (m : ℕ) → Bits m ≃ Fin (2^m)
  | 0 => Equiv.refl _
  | m+1 => ((Equiv.sumCongr (encode m) (encode m)).trans finSumFinEquiv).trans
      (finCongr (by rw [pow_succ]; omega))

theorem encode_left (m : ℕ) (i : Bits m) :
    ((encode (m+1) (Sum.inl i) : Fin (2^(m+1))) : ℕ) = (encode m i : ℕ) := by
  rfl

theorem encode_right (m : ℕ) (i : Bits m) :
    ((encode (m+1) (Sum.inr i) : Fin (2^(m+1))) : ℕ) = 2^m + (encode m i : ℕ) := by
  rfl

noncomputable def proj : (m : ℕ) → Mat (Bits m)
  | 0 => 1
  | m+1 => nextP (proj m)

noncomputable def lower : (m : ℕ) → Mat (Bits m)
  | 0 => 0
  | m+1 => nextT (proj m) (lower m)

noncomputable def aux : (m : ℕ) → Mat (Bits m)
  | 0 => 0
  | m+1 => nextD (proj m) (aux m)

theorem proj_symm : ∀ m, (proj m).transpose = proj m
  | 0 => transpose_one
  | m+1 => nextP_symm (proj_symm m)

theorem proj_idem : ∀ m, proj m * proj m = proj m
  | 0 => one_mul _
  | m+1 => nextP_idem (proj_idem m)

theorem proj_nonneg (m : ℕ) : 0 ≤ proj m := by
  have h : star (proj m) = proj m := (show star _ = (proj m).transpose by rfl).trans (proj_symm m)
  simpa only [h,proj_idem] using star_mul_self_nonneg (proj m)

theorem proj_le_one (m : ℕ) : proj m ≤ 1 := by
  have h : star (proj m) = proj m := (show star _ = (proj m).transpose by rfl).trans (proj_symm m)
  have hh := star_mul_self_nonneg (1-proj m)
  simpa only [star_sub,star_one,h,sub_mul,mul_sub,one_mul,mul_one,proj_idem,
    sub_self,sub_zero,sub_nonneg] using hh

theorem proj_mul_aux : ∀ m, proj m * aux m = 0
  | 0 => mul_zero _
  | m+1 => nextP_mul_D (proj_mul_aux m)

theorem gram_le : ∀ m, (aux m).transpose * aux m ≤ (m : ℝ) • (1 : Mat (Bits m))
  | 0 => by simp [aux]
  | m+1 => by
    change (nextD (proj m) (aux m)).transpose * nextD (proj m) (aux m) ≤ _
    rw [gram_step (proj_symm m) (proj_idem m) (proj_mul_aux m)]
    have h := add_le_add (dup_mono (gram_le m)) (proj_le_one (m+1))
    rw [show proj (m+1) = nextP (proj m) from rfl] at h
    simp only [dup_smul, dup_one] at h
    rw [Nat.cast_succ,add_smul,one_smul]
    exact h

theorem skew_gram : ∀ m, lower m - (lower m).transpose = (aux m).transpose - aux m
  | 0 => by simp [lower,aux]
  | m+1 => skew_step (proj_symm m) (skew_gram m)

theorem symm_lower : ∀ m, 0 ≤ lower m + (lower m).transpose + 1 - proj m
  | 0 => by simp [lower,proj]
  | m+1 => by
    change 0 ≤ nextT (proj m) (lower m) + (nextT (proj m) (lower m)).transpose + 1 - nextP (proj m)
    rw [symm_step (proj_symm m)]
    exact add_nonneg (dup_nonneg (symm_lower m)) (proj_nonneg (m+1))

theorem proj_eigen : ∀ m, (lower m + (lower m).transpose) * proj m = (m : ℝ) • proj m
  | 0 => by simp [lower]
  | m+1 => by
    change (nextT (proj m) (lower m) + (nextT (proj m) (lower m)).transpose) * nextP (proj m) = _ • nextP (proj m)
    rw [Nat.cast_succ]
    exact eigen_step (m : ℝ) (proj_symm m) (proj_idem m) (proj_eigen m)

theorem proj_entries (m : ℕ) : ∀ i j : Bits m, proj m i j = (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero =>
    intro i j
    change Fin 1 at i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    change (1 : Mat (Fin 1)) i i = (2 : ℝ)⁻¹ ^ 0
    simp
  | succ m ih =>
    intro i j
    change Bits m ⊕ Bits m at i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [proj, nextP, Matrix.fromBlocks, ih, pow_succ, mul_comm]

theorem strictly_lower (m : ℕ) : ∀ i j : Bits m, encode m i ≤ encode m j → lower m i j = 0 := by
  induction m with
  | zero => exact fun _ _ _ ↦ rfl
  | succ m ih =>
    intro i j h
    change Bits m ⊕ Bits m at i j
    rcases i with i|i <;> rcases j with j|j
    · exact ih i j h
    · rfl
    · have hh : (encode (m+1) (.inr i) : ℕ) ≤ (encode (m+1) (.inl j) : ℕ) := h
      rw [encode_right,encode_left] at hh
      have := (encode m j).isLt
      omega
    · have hh : (encode (m+1) (.inr i) : ℕ) ≤ (encode (m+1) (.inr j) : ℕ) := h
      rw [encode_right,encode_right] at hh
      exact ih i j (Nat.le_of_add_le_add_left hh)

end MO387302.Dyadic
