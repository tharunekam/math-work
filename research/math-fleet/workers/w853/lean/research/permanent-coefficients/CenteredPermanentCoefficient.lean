import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MathFleet.W853

/-- The total integer sign of the permutations fixing a map is its injectivity
indicator.  A swap inside any nonsingleton fiber reverses the sign. -/
theorem stabilizer_sign_sum {k n : ℕ} (f : Fin k → Fin n) :
    (∑ σ : Equiv.Perm (Fin k),
      if f ∘ σ = f then (Equiv.Perm.sign σ : ℤ) else 0) =
      if Function.Injective f then 1 else 0 := by
  classical
  by_cases hi : Function.Injective f
  · have hiff (σ : Equiv.Perm (Fin k)) : f ∘ σ = f ↔ σ = 1 := by
      constructor
      · intro hs
        apply Equiv.ext
        intro i
        exact hi (congrFun hs i)
      · rintro rfl
        rfl
    simp [hiff, hi]
  · have hex : ∃ a b : Fin k, f a = f b ∧ a ≠ b := by
      by_contra hn
      apply hi
      intro a b heq
      by_contra hab
      exact hn ⟨a, b, heq, hab⟩
    obtain ⟨a, b, heq, hab⟩ := hex
    have hswap (i : Fin k) : f (Equiv.swap a b i) = f i := by
      by_cases ha : i = a
      · subst i
        simpa only [Equiv.swap_apply_left] using heq.symm
      by_cases hb : i = b
      · subst i
        simpa only [Equiv.swap_apply_right] using heq
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    let W (σ : Equiv.Perm (Fin k)) : ℤ :=
      if f ∘ σ = f then (Equiv.Perm.sign σ : ℤ) else 0
    have flip (σ : Equiv.Perm (Fin k)) : W (Equiv.swap a b * σ) = -W σ := by
      have hp : f ∘ (Equiv.swap a b * σ) = f ∘ σ := by
        funext i
        exact hswap (σ i)
      dsimp only [W]
      rw [hp]
      by_cases hf : f ∘ σ = f <;> simp [hf, Equiv.Perm.sign_swap hab]
    have hs : (∑ σ, W σ) = ∑ σ, -W σ := by
      apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b))
      intro σ
      change W σ = -W (Equiv.swap a b * σ)
      rw [flip, neg_neg]
    rw [Finset.sum_neg_distrib] at hs
    rw [if_neg hi]
    change (∑ σ, W σ) = 0
    omega

end MathFleet.W853

namespace MathFleet.W853

private theorem sum_embeddings {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ e : Fin k ↪ Fin n, w e) =
      ∑ f : Fin k → Fin n, if Function.Injective f then w f else 0 := by
  classical
  let e : (Fin k ↪ Fin n) ≃ {f : Fin k → Fin n // Function.Injective f} :=
    { toFun := fun x => ⟨x, x.injective⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl }
  calc
    _ = ∑ x : {f : Fin k → Fin n // Function.Injective f}, w x.1 := by
      apply Fintype.sum_equiv e
      intro x
      rfl
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f), w f := by
      symm
      apply Finset.sum_subtype
      intro f
      simp
    _ = _ := by rw [Finset.sum_filter]

/-- A weighted sum over pairs of injections is a signed sum over two independent
domain permutations and unrestricted pairs of maps fixed by those permutations. -/
theorem signed_injection_weight {k n : ℕ}
    (w : (Fin k → Fin n) → (Fin k → Fin n) → ℝ) :
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, w e h) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
        if f ∘ σ = f ∧ g ∘ τ = g then
          (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) * w f g
        else 0 := by
  classical
  let T (f g : Fin k → Fin n) (σ τ : Equiv.Perm (Fin k)) : ℝ :=
    if f ∘ σ = f ∧ g ∘ τ = g then
      (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) * w f g
    else 0
  have point (f g : Fin k → Fin n) :
      (if Function.Injective f ∧ Function.Injective g then w f g else 0) =
        ∑ σ, ∑ τ, T f g σ τ := by
    calc
      _ = ((if Function.Injective f then (1 : ℤ) else 0) *
           (if Function.Injective g then (1 : ℤ) else 0)) • w f g := by
        by_cases hf : Function.Injective f <;> by_cases hg : Function.Injective g <;>
          simp [hf, hg]
      _ = _ := by
        rw [← stabilizer_sign_sum f, ← stabilizer_sign_sum g]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hf : f ∘ σ = f <;> by_cases hg : g ∘ τ = g <;>
          simp [T, hf, hg, zsmul_eq_mul]
  calc
    _ = ∑ e : Fin k ↪ Fin n, ∑ g : Fin k → Fin n,
          if Function.Injective g then w e g else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact sum_embeddings (fun g => w e g)
    _ = ∑ f : Fin k → Fin n, (if Function.Injective f then
          ∑ g : Fin k → Fin n, (if Function.Injective g then w f g else 0) else 0) :=
      sum_embeddings _
    _ = ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
          if Function.Injective f ∧ Function.Injective g then w f g else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : Function.Injective f <;> simp [hf]
    _ = ∑ f, ∑ g, ∑ σ, ∑ τ, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      exact point f g
    _ = ∑ f, ∑ σ, ∑ g, ∑ τ, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm
    _ = ∑ σ, ∑ f, ∑ g, ∑ τ, T f g σ τ := Finset.sum_comm
    _ = ∑ σ, ∑ f, ∑ τ, ∑ g, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm
    _ = ∑ σ, ∑ τ, ∑ f, ∑ g, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      exact Finset.sum_comm

/-- The matrix-product specialization used in the signed graph expansion. -/
theorem signed_injection_expansion {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i)) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
        if f ∘ σ = f ∧ g ∘ τ = g then
          (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
            ∏ i : Fin k, B (f i) (g i)
        else 0 :=
  signed_injection_weight (fun f g : Fin k → Fin n => ∏ i : Fin k, B (f i) (g i))

end MathFleet.W853

namespace MathFleet.W853

/-- An edge index fixed by the permutation can be summed independently of the
remaining indices. A zero sum in that coordinate kills the entire product. -/
theorem fixed_slot_sum_zero {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (a : Fin k) (ha : σ a = a) (w : Fin k → Fin n → ℝ)
    (hz : (∑ u, w a u) = 0) :
    (∑ f : Fin k → Fin n, if f ∘ σ = f then ∏ i, w i (f i) else 0) = 0 := by
  classical
  let move (i : {j : Fin k // j ≠ a}) : {j : Fin k // j ≠ a} :=
    ⟨σ i.1, fun h => i.2 (σ.injective (h.trans ha.symm))⟩
  let rest (h : {j : Fin k // j ≠ a} → Fin n) : ℝ :=
    if ∀ i, h (move i) = h i then ∏ i, w i.1 (h i) else 0
  have hfix (f : Fin k → Fin n) :
      f ∘ σ = f ↔ ∀ i : {j : Fin k // j ≠ a}, f (move i).1 = f i.1 := by
    constructor
    · intro h i
      exact congrFun h i.1
    · intro h
      funext i
      by_cases hi : i = a
      · subst i
        change f (σ a) = f a
        rw [ha]
      · exact h ⟨i, hi⟩
  calc
    _ = ∑ z : Fin n × ({j : Fin k // j ≠ a} → Fin n), w a z.1 * rest z.2 := by
      apply Fintype.sum_equiv (Equiv.funSplitAt a (Fin n))
      intro f
      change (if f ∘ σ = f then ∏ i, w i (f i) else 0) =
        w a (f a) * rest (fun i => f i.1)
      by_cases hf : f ∘ σ = f
      · have hr : rest (fun i => f i.1) =
              ∏ i : {j : Fin k // j ≠ a}, w i.1 (f i.1) :=
          if_pos ((hfix f).mp hf)
        rw [if_pos hf, hr]
        exact Fintype.prod_eq_mul_prod_subtype_ne (fun i => w i (f i)) a
      · have hr : rest (fun i => f i.1) = 0 :=
          if_neg (fun h => hf ((hfix f).mpr h))
        rw [if_neg hf, hr, mul_zero]
    _ = ∑ u : Fin n, ∑ h : {j : Fin k // j ≠ a} → Fin n, w a u * rest h :=
      Fintype.sum_prod_type _
    _ = ∑ h : {j : Fin k // j ≠ a} → Fin n, ∑ u : Fin n, w a u * rest h :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro h _
      rw [← Finset.sum_mul, hz, zero_mul]

/-- A fixed point on either side of a centered matrix contraction forces it to
vanish. The two centering hypotheses are stated as actual row and column sums. -/
theorem centered_fixed_point_contraction {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0)
    (σ τ : Equiv.Perm (Fin k))
    (hfix : (∃ a, σ a = a) ∨ (∃ a, τ a = a)) :
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) = 0 := by
  classical
  rcases hfix with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro g _
    by_cases hg : g ∘ τ = g
    · simpa [hg] using
        (fixed_slot_sum_zero σ a ha (fun i u => B u (g i)) (col (g a)))
    · simp [hg]
  · apply Finset.sum_eq_zero
    intro f _
    by_cases hf : f ∘ σ = f
    · simpa [hf] using
        (fixed_slot_sum_zero τ a ha (fun i v => B (f i) v) (row (f a)))
    · simp [hf]

end MathFleet.W853

namespace MathFleet.W853

private theorem invariant_pow {k n : ℕ} {σ : Equiv.Perm (Fin k)}
    (f : Fin k → Fin n) (hf : f ∘ σ = f) (m : ℕ) :
    ∀ i, f ((σ ^ m) i) = f i := by
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [pow_succ]
    exact (ih (σ i)).trans (congrFun hf i)

/-- Giving labels to the cycles of a permutation is equivalent to giving
labels to its indices with the condition that the permutation preserves them. -/
private noncomputable def cycleLabelEquiv {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    {f : Fin k → Fin n // f ∘ σ = f} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) where
  toFun f := Quotient.lift f.1 (by
    intro i j hij
    obtain ⟨m, hm⟩ := (show σ.SameCycle i j from hij).exists_nat_pow_eq
    rw [← hm]
    exact (invariant_pow f.1 f.2 m i).symm)
  invFun h := ⟨fun i => h (Quotient.mk _ i), by
    funext i
    apply congrArg h
    apply Quotient.sound
    exact (Equiv.Perm.SameCycle.refl σ i).apply_left⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv h := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)

/-- Sum over actual cycle labels, including labels shared by different cycles. -/
theorem fixed_label_sum_cycle {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (w : (Fin k → Fin n) → ℝ) :
    (∑ f : Fin k → Fin n, if f ∘ σ = f then w f else 0) =
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
        w (fun i => a (Quotient.mk _ i)) := by
  classical
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => f ∘ σ = f), w f := by
      rw [Finset.sum_filter]
    _ = ∑ f : {f : Fin k → Fin n // f ∘ σ = f}, w f.1 := by
      apply Finset.sum_subtype
      intro f
      simp
    _ = _ := by
      apply Fintype.sum_equiv (cycleLabelEquiv σ)
      intro f
      rfl

/-- Each index is an edge between its two cycles. The contraction is the sum
of the edge product over all independent assignments to these two vertex sets. -/
theorem cycle_incidence_contraction {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin k)) :
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) =
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
      ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i)) := by
  classical
  let W (f g : Fin k → Fin n) := ∏ i, B (f i) (g i)
  calc
    _ = ∑ f : Fin k → Fin n, (if f ∘ σ = f then
          ∑ g : Fin k → Fin n, (if g ∘ τ = g then W f g else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f ∘ σ = f <;> simp [hf, W]
    _ = ∑ f : Fin k → Fin n, (if f ∘ σ = f then
          ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
            W f (fun i => b (Quotient.mk _ i)) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [fixed_label_sum_cycle τ (W f)]
    _ = _ := fixed_label_sum_cycle σ
      (fun f => ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        W f (fun i => b (Quotient.mk _ i)))

end MathFleet.W853

namespace MathFleet.W853

private theorem restrict_derangements {k : ℕ}
    (W : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → ℝ)
    (zero_fixed : ∀ σ τ, ((∃ a, σ a = a) ∨ (∃ a, τ a = a)) → W σ τ = 0) :
    (∑ σ, ∑ τ, W σ τ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
        W σ τ := by
  classical
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : ∀ i, σ i ≠ i
  · rw [if_pos hs]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases ht : ∀ i, τ i ≠ i
    · rw [if_pos ht]
    · rw [if_neg ht]
      apply zero_fixed
      right
      by_contra h
      apply ht
      intro i hi
      exact h ⟨i, hi⟩
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro τ _
    apply zero_fixed
    left
    by_contra h
    apply hs
    intro i hi
    exact h ⟨i, hi⟩

/-- The two-sided injection sum for a centered real matrix is a signed sum over
pairs of derangements and all assignments to the vertices of their cycle
incidence graph. Multiplicities of labels and parallel edges are retained. -/
theorem centered_derangement_cycles {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0) :
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
        ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
        ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
          ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i)) := by
  classical
  let C (σ τ : Equiv.Perm (Fin k)) : ℝ :=
    ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0
  let coeff (σ τ : Equiv.Perm (Fin k)) : ℝ :=
    (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ)
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
          if f ∘ σ = f ∧ g ∘ τ = g then coeff σ τ * ∏ i, B (f i) (g i) else 0 :=
      signed_injection_expansion B
    _ = ∑ σ, ∑ τ, coeff σ τ * C σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      dsimp only [C]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : f ∘ σ = f ∧ g ∘ τ = g <;> simp [h]
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
          coeff σ τ * C σ τ := by
      apply restrict_derangements
      intro σ τ h
      have hC : C σ τ = 0 := centered_fixed_point_contraction B row col σ τ h
      rw [hC, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      exact congrArg (fun z : ℝ => coeff σ τ * z) (cycle_incidence_contraction B σ τ)

end MathFleet.W853

namespace MathFleet.W853

/-- OMA writes the permuted index on the right. Mathlib writes it on the left. -/
theorem oma_permanent_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    OMA.S_oeis_a085807.matrixPerm M = M.permanent := by
  calc
    _ = M.transpose.permanent := rfl
    _ = _ := Matrix.permanent_transpose M

/-- The corresponding formula over the reals has the right orientation for
arbitrary integer matrices, including nonsymmetric ones. -/
theorem oma_permanent_cast_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (OMA.S_oeis_a085807.matrixPerm M : ℝ) =
      (Matrix.of (fun i j : Fin n => (M i j : ℝ))).permanent := by
  rw [oma_permanent_eq]
  simp [Matrix.permanent]

/-- Extending the prescribed k row/column matches leaves (n−k)! permutations. -/
theorem permutation_completion_card {k n : ℕ} (e h : Fin k ↪ Fin n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, σ (e i) = h i} =
      (n - k).factorial := by
  classical
  let V := e.toEquivRange.symm.trans h.toEquivRange
  let ρ : Equiv.Perm (Fin n) := V.extendSubtype
  have he (i : Fin k) : ρ (e i) = h i := by
    change V.extendSubtype (e i) = h i
    rw [V.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
    change h (e.toEquivRange.symm ⟨e i, _⟩) = h i
    rw [e.toEquivRange_symm_apply_self]
  let E₀ := Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin n => x ∉ Set.range e)
  let E₁ : {σ : Equiv.Perm (Fin n) // ∀ x, ¬ (x ∉ Set.range e) → σ x = x} ≃
      {σ : Equiv.Perm (Fin n) // ∀ i, σ (e i) = e i} :=
    Equiv.subtypeEquivRight (fun σ => by
      constructor
      · intro hs i
        exact hs (e i) (fun hn => hn (Set.mem_range_self i))
      · intro hs x hx
        obtain ⟨i, rfl⟩ : x ∈ Set.range e := Classical.byContradiction hx
        exact hs i)
  let E₂ : {σ : Equiv.Perm (Fin n) // ∀ i, σ (e i) = e i} ≃
      {σ : Equiv.Perm (Fin n) // ∀ i, σ (e i) = h i} :=
    (Equiv.mulLeft ρ).subtypeEquiv (fun σ => by
      constructor
      · intro hs i
        change ρ (σ (e i)) = h i
        rw [hs i, he i]
      · intro hs i
        apply ρ.injective
        exact (hs i).trans (he i).symm)
  have hc : Fintype.card (Set.range e) = k := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e.toEquivRange).symm
  calc
    _ = Fintype.card (Equiv.Perm {x : Fin n // x ∉ Set.range e}) :=
      Fintype.card_congr ((E₀.trans E₁).trans E₂).symm
    _ = _ := by
      rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, hc]

private theorem sum_permutation_extensions {k n : ℕ} (e : Fin k ↪ Fin n)
    (w : (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), w (e.trans σ.toEmbedding)) =
      ((n - k).factorial : ℝ) * ∑ h : Fin k ↪ Fin n, w h := by
  classical
  let p (σ : Equiv.Perm (Fin n)) := e.trans σ.toEmbedding
  rw [← Fintype.sum_fiberwise p (fun σ => w (p σ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  let E : {σ : Equiv.Perm (Fin n) // p σ = h} ≃
      {σ : Equiv.Perm (Fin n) // ∀ i, σ (e i) = h i} :=
    Equiv.subtypeEquivRight (fun σ => by
      constructor
      · intro hs i
        exact congrArg (fun g : Fin k ↪ Fin n => g i) hs
      · intro hs
        exact Function.Embedding.ext hs)
  have hc := (Fintype.card_congr E).trans (permutation_completion_card e h)
  calc
    _ = ∑ _σ : {σ : Equiv.Perm (Fin n) // p σ = h}, w h := by
      apply Finset.sum_congr rfl
      intro σ _
      exact congrArg w σ.2
    _ = _ := by simp [hc, nsmul_eq_mul]

private noncomputable def imageOrdering {n k : ℕ} (s : Finset (Fin n)) :
    {e : Fin k ↪ Fin n // Finset.univ.map e = s} ≃ (Fin k ≃ ↥s) where
  toFun x := by
    let label (i : Fin k) : ↥s := ⟨x.1 i,
      (congrArg (fun t : Finset (Fin n) => x.1 i ∈ t) x.2).mp
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
    apply Equiv.ofBijective label
    constructor
    · intro i j hij
      exact x.1.injective (congrArg Subtype.val hij)
    · intro j
      have h : j.1 ∈ Finset.univ.map x.1 :=
        (congrArg (fun t : Finset (Fin n) => j.1 ∈ t) x.2).mpr j.2
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact ⟨i, Subtype.ext hi⟩
  invFun a := ⟨a.toEmbedding.trans (Function.Embedding.subtype (· ∈ s)), by
    ext j
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact (a i).2
    · intro h
      obtain ⟨i, hi⟩ := a.surjective ⟨j, h⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv a := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

/-- Each unordered k-subset gives exactly k! ordered embeddings. -/
theorem ordered_row_sum {k n : ℕ} (w : Fin n → ℝ) :
    (∑ e : Fin k ↪ Fin n, ∏ i : Fin k, w (e i)) =
      (k.factorial : ℝ) *
        ∑ s : Finset (Fin n), if s.card = k then ∏ i ∈ s, w i else 0 := by
  classical
  let p (e : Fin k ↪ Fin n) := Finset.univ.map e
  rw [← Fintype.sum_fiberwise p (fun e => ∏ i, w (e i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.card = k
  · let E : Fin k ≃ ↥s := Fintype.equivOfCardEq (by simpa using hs.symm)
    have hc : Fintype.card {e : Fin k ↪ Fin n // p e = s} = k.factorial := by
      calc
        _ = Fintype.card (Fin k ≃ ↥s) := Fintype.card_congr (imageOrdering s)
        _ = _ := by rw [Fintype.card_equiv E, Fintype.card_fin]
    rw [if_pos hs]
    calc
      _ = ∑ _e : {e : Fin k ↪ Fin n // p e = s}, ∏ i ∈ s, w i := by
        apply Finset.sum_congr rfl
        intro e _
        calc
          _ = ∏ j ∈ Finset.univ.map e.1, w j := (Finset.prod_map Finset.univ e.1 w).symm
          _ = _ := by rw [show Finset.univ.map e.1 = s from e.2]
      _ = _ := by simp [hc, nsmul_eq_mul]
  · have empty : IsEmpty {e : Fin k ↪ Fin n // p e = s} := ⟨fun e => by
      apply hs
      exact (congrArg Finset.card e.2).symm.trans (by simp [p])⟩
    letI := empty
    simp [hs]

end MathFleet.W853

namespace MathFleet.W853

private theorem coefficient_linear_product {k n : ℕ} (c : ℝ) (b : Fin n → ℝ) :
    (∏ i : Fin n, (Polynomial.C (b i) * Polynomial.X + Polynomial.C c)).coeff k =
      c ^ (n - k) * ∑ s : Finset (Fin n),
        if s.card = k then ∏ i ∈ s, b i else 0 := by
  classical
  rw [Fintype.prod_add, Polynomial.finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have term :
      (∏ i ∈ s, Polynomial.C (b i) * Polynomial.X) *
          (∏ _i ∈ sᶜ, Polynomial.C c) =
        Polynomial.C ((∏ i ∈ s, b i) * c ^ (n - s.card)) * Polynomial.X ^ s.card := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      map_mul, map_pow, map_prod]
    ac_rfl
  rw [term, Polynomial.coeff_C_mul_X_pow]
  by_cases hs : s.card = k
  · simp [hs, mul_comm]
  · simp [hs, Ne.symm hs]

/-- An integral-counting form with no division. This holds even for k>n,
where both sides vanish. c is an arbitrary constant baseline. -/
theorem permanent_coefficient_ordered {k n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (k.factorial : ℝ) *
      (Matrix.of (fun i j : Fin n => Polynomial.C (B i j) * Polynomial.X + Polynomial.C c)).permanent.coeff k =
    c ^ (n - k) * ((n-k).factorial : ℝ) *
      ∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i) := by
  classical
  let M := Matrix.of (fun i j : Fin n => Polynomial.C (B i j) * Polynomial.X + Polynomial.C c)
  have ho : M.permanent = ∑ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (Polynomial.C (B i (σ i)) * Polynomial.X + Polynomial.C c) := by
    calc
      _ = M.transpose.permanent := (Matrix.permanent_transpose M).symm
      _ = _ := rfl
  calc
    _ = (k.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin n),
          c ^ (n-k) * ∑ s : Finset (Fin n), (if s.card = k then ∏ i ∈ s, B i (σ i) else 0) := by
      change (k.factorial : ℝ) * M.permanent.coeff k = _
      rw [ho, Polynomial.finsetSum_coeff]
      simp_rw [coefficient_linear_product]
    _ = c ^ (n-k) * ∑ σ : Equiv.Perm (Fin n),
          (k.factorial : ℝ) * ∑ s : Finset (Fin n),
            (if s.card = k then ∏ i ∈ s, B i (σ i) else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = c ^ (n-k) * ∑ σ : Equiv.Perm (Fin n), ∑ e : Fin k ↪ Fin n,
          ∏ i, B (e i) (σ (e i)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact (ordered_row_sum (k := k) (fun i => B i (σ i))).symm
    _ = c ^ (n-k) * ∑ e : Fin k ↪ Fin n, ∑ σ : Equiv.Perm (Fin n),
          ∏ i, B (e i) (σ (e i)) := by
      congr 1
      exact Finset.sum_comm
    _ = c ^ (n-k) * ∑ e : Fin k ↪ Fin n, ((n-k).factorial : ℝ) *
          ∑ h : Fin k ↪ Fin n, ∏ i, B (e i) (h i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      exact sum_permutation_extensions e (fun h => ∏ i, B (e i) (h i))
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- Coefficient of the polynomial permanent of cJ−tB, with J the all-ones
matrix. For the stochastic constant matrix take c=1/n. -/
theorem permanent_coefficient_injections {k n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (fun i j : Fin n => Polynomial.C c - Polynomial.X * Polynomial.C (B i j))).permanent.coeff k =
      (((n-k).factorial : ℝ) / (k.factorial : ℝ)) * c ^ (n-k) * (-1 : ℝ) ^ k *
        ∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i) := by
  classical
  let D := Matrix.of (fun i j : Fin n => -B i j)
  let P := Matrix.of (fun i j : Fin n => Polynomial.C c - Polynomial.X * Polynomial.C (B i j))
  have hp : (Matrix.of (fun i j : Fin n => Polynomial.C (D i j) * Polynomial.X + Polynomial.C c)) = P := by
    ext i j
    change Polynomial.C (-B i j) * Polynomial.X + Polynomial.C c =
      Polynomial.C c - Polynomial.X * Polynomial.C (B i j)
    rw [map_neg]
    ring
  have hs :
      (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i, D (e i) (h i)) =
        (-1 : ℝ) ^ k * ∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i, B (e i) (h i) := by
    have hd (i j : Fin n) : D i j = (-1 : ℝ) * B i j := by simp [D]
    simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.mul_sum]
  have hh := permanent_coefficient_ordered (k := k) c D
  rw [hp, hs] at hh
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  calc
    _ = (c ^ (n-k) * ((n-k).factorial : ℝ) *
         ((-1 : ℝ) ^ k * ∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i, B (e i) (h i))) /
         (k.factorial : ℝ) := by
      apply (eq_div_iff hk).2
      exact (mul_comm _ _).trans hh
    _ = _ := by ring

end MathFleet.W853

namespace MathFleet.W853

/-- Coefficient of the permanent normalized by n!/n^n, with the constant
matrix J_ij=1/n, expressed as signed contractions of actual cycle vertices.
The k factors remain indexed by the original, distinct edge labels. -/
theorem centered_permanent_coefficient {k n : ℕ} (hk : k ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0) :
    (Polynomial.C ((n : ℝ) ^ n / (n.factorial : ℝ)) *
      (Matrix.of (fun i j : Fin n =>
        Polynomial.C ((n : ℝ)⁻¹) - Polynomial.X * Polynomial.C (B i j))).permanent).coeff k =
      ((n : ℝ) ^ k / (n.descFactorial k : ℝ)) * ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
        ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
        ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
          ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i)) := by
  classical
  let Z : ℝ :=
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
    ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
      (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
      ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i))
  have hZ : (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i, B (e i) (h i)) = Z :=
    centered_derangement_cycles B row col
  have hpow : (n : ℝ)^n * ((n : ℝ)⁻¹)^(n-k) = (n : ℝ)^k := by
    by_cases hn : n = 0
    · have hk0 : k = 0 := by omega
      subst k
      subst n
      norm_num
    · have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have he : k + (n-k) = n := by omega
      calc
        _ = ((n : ℝ)^k * (n : ℝ)^(n-k)) * ((n : ℝ)⁻¹)^(n-k) := by rw [← pow_add, he]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, mul_one]
  have hfac : (n.factorial : ℝ) = ((n-k).factorial : ℝ) * (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
  have hsub : ((n-k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  have hdesc : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have hratio : ((n-k).factorial : ℝ) / (n.factorial : ℝ) = 1 / (n.descFactorial k : ℝ) := by
    rw [hfac]
    field_simp [hsub, hdesc]
  calc
    _ = ((n : ℝ)^n * ((n : ℝ)⁻¹)^(n-k)) *
        (((n-k).factorial : ℝ) / (n.factorial : ℝ)) *
        ((-1 : ℝ)^k / (k.factorial : ℝ)) * Z := by
      rw [Polynomial.coeff_C_mul, permanent_coefficient_injections, hZ]
      ring
    _ = _ := by
      change _ = ((n : ℝ)^k / (n.descFactorial k : ℝ)) *
        ((-1 : ℝ)^k / (k.factorial : ℝ)) * Z
      rw [hpow, hratio]
      ring

end MathFleet.W853
