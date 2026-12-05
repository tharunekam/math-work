import W251Sampling

/-! # Relabeling and symmetrizing ordered vertex samples -/

open scoped BigOperators

namespace W251Symmetry

open W251Sampling

private def relabel {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k → Fin n) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

private def relabelEmbedding {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k ↪ Fin n) where
  toFun f := σ.toEmbedding.trans f
  invFun f := σ.symm.toEmbedding.trans f
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    exact congrArg f (σ.apply_symm_apply i)
  right_inv f := by
    apply Function.Embedding.ext
    intro i
    exact congrArg f (σ.symm_apply_apply i)

/-- Relabeling positions preserves the total of any statistic on ordered samples. -/
theorem sum_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ) (σ : Equiv.Perm (Fin k)) :
    (∑ f : Fin k → Fin n, w (f ∘ σ)) = ∑ f, w f :=
  Equiv.sum_comp (relabel (n := n) σ) w

private theorem sum_embeddings {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ f ∈ injectiveMaps k n, w f) = ∑ e : Fin k ↪ Fin n, w e := by
  simp only [injectiveMaps, Finset.sum_map]
  rfl

/-- The same change of labels is a bijection on injective samples. -/
theorem sum_injective_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    (∑ f ∈ injectiveMaps k n, w (f ∘ σ)) = ∑ f ∈ injectiveMaps k n, w f := by
  rw [sum_embeddings, sum_embeddings]
  exact Equiv.sum_comp (relabelEmbedding (n := n) σ) (fun e : Fin k ↪ Fin n => w e)

/-- Average the statistic on a labeled sample over every permutation of its slots. -/
noncomputable def symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) (f : Fin k → Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin k), w (f ∘ σ)) / k.factorial

/-- The averaged statistic has identical values on isomorphic labelings of
the same ordered sample. -/
theorem symmetrize_relabel {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (f : Fin k → Fin n) (τ : Equiv.Perm (Fin k)) :
    symmetrize w (f ∘ τ) = symmetrize w f := by
  unfold symmetrize
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin k) => w (f ∘ σ))

private theorem sum_symmetrize_of_invariant {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (s : Finset (Fin k → Fin n))
    (h : ∀ σ : Equiv.Perm (Fin k), (∑ f ∈ s, w (f ∘ σ)) = ∑ f ∈ s, w f) :
    (∑ f ∈ s, symmetrize w f) = ∑ f ∈ s, w f := by
  unfold symmetrize
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp [ne_of_gt hpos]

/-- Symmetrization preserves the with-replacement expectation. -/
theorem average_symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    extensionAverage k n (symmetrize w) = extensionAverage k n w := by
  unfold extensionAverage
  rw [sum_symmetrize_of_invariant w Finset.univ (sum_relabel w)]

/-- Symmetrization also preserves the without-replacement expectation. -/
theorem injective_average_symmetrize {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ f ∈ injectiveMaps k n, symmetrize w f) / (n.descFactorial k : ℝ) =
      (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
  rw [sum_symmetrize_of_invariant w (injectiveMaps k n) (sum_injective_relabel w)]

/-- A pointwise nonnegative certificate on unlabeled configurations yields a
nonnegative average of the original labeled expression on injective samples. -/
theorem injective_average_nonneg {k n : ℕ} (w : (Fin k → Fin n) → ℝ)
    (h : ∀ f, Function.Injective f → 0 ≤ symmetrize w f) :
    0 ≤ (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
  rw [← injective_average_symmetrize w]
  exact div_nonneg (Finset.sum_nonneg fun f hf => h f (mem_injectiveMaps.mp hf))
    (Nat.cast_nonneg _)

/-- Transfer a pointwise lower bound checked on unlabeled injective samples
to the fully independent sampling model, with the explicit collision loss. -/
theorem with_replacement_lower {k n : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (L U M : ℝ) (hLU : L < U)
    (hw : ∀ f, L ≤ w f ∧ w f ≤ U)
    (h : ∀ f, Function.Injective f → M ≤ symmetrize w f) :
    M - (U - L) * ((k.choose 2 : ℝ) / n) ≤ extensionAverage k n w := by
  have hcount : 0 < (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk)
  have hmean : M ≤ (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ) := by
    rw [← injective_average_symmetrize w]
    apply (le_div_iff₀ hcount).2
    calc
      _ = ∑ _f ∈ injectiveMaps k n, M := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun f hf => h f (mem_injectiveMaps.mp hf)
  have her := bounded_average_injective_error k n hk hn w L U hLU hw
  linarith [(abs_le.mp her).1]

end W251Symmetry
