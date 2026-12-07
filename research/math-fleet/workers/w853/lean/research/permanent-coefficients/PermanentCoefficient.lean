import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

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
