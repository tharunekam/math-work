import Mathlib

namespace Erdos132.WeightedGramDescent

noncomputable section

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Rank one with nonnegative diagonal, with no assumption of square roots in K. -/
def consistent (G : V → V → K) : Prop :=
  (∀ i, 0 ≤ G i i) ∧
  (∀ i j, G i j ^ 2 = G i i * G j j) ∧
  (∀ t i j, G i j * G t t = G i t * G j t)

/-- A positive weighted square factor exists over the original ordered field.
The weight need not be a square. In the nonzero case it is a diagonal pivot. -/
theorem weighted_iff_consistent (G : V → V → K) :
    (∃ c : K, 0 < c ∧ ∃ y : V → K, ∀ i j, G i j = c * (y i * y j)) ↔
    consistent G := by
  classical
  constructor
  · rintro ⟨c, hc, y, hy⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hy i i]
      exact mul_nonneg hc.le (mul_self_nonneg _)
    · intro i j
      rw [hy i j, hy i i, hy j j]
      ring
    · intro t i j
      rw [hy i j, hy t t, hy i t, hy j t]
      ring
  · rintro ⟨hd, hp, hm⟩
    by_cases hz : ∀ t, G t t = 0
    · refine ⟨1, zero_lt_one, fun _ => 0, ?_⟩
      intro i j
      have h := hp i j
      rw [hz i, hz j, mul_zero, pow_two] at h
      have h0 : G i j = 0 := (mul_eq_zero.mp h).elim id id
      simp [h0]
    · push_neg at hz
      obtain ⟨t, ht⟩ := hz
      have hc : 0 < G t t := lt_of_le_of_ne (hd t) (Ne.symm ht)
      refine ⟨G t t, hc, fun i => G i t / G t t, ?_⟩
      intro i j
      calc
        G i j = (G i t * G j t) / G t t := (eq_div_iff ht).mpr (hm t i j)
        _ = G t t * ((G i t / G t t) * (G j t / G t t)) := by
          field_simp [ht] <;> ring

/-- A real outer square descends to a positive weighted factor over any
ordered subfield (or any field admitting an order-preserving real embedding).
The converse only needs one real square root, of the single weight. -/
theorem real_factor_iff_weighted (f : K →+* ℝ) (hf : StrictMono f)
    (G : V → V → K) :
    (∃ z : V → ℝ, ∀ i j, f (G i j) = z i * z j) ↔
    (∃ c : K, 0 < c ∧ ∃ y : V → K, ∀ i j, G i j = c * (y i * y j)) := by
  constructor
  · rintro ⟨z, hz⟩
    apply (weighted_iff_consistent G).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_contra! hn
      have h : f (G i i) < 0 := by simpa using hf hn
      rw [hz i i] at h
      exact (not_lt_of_ge (mul_self_nonneg (z i))) h
    · intro i j
      apply f.injective
      simp only [map_pow, map_mul, hz]
      ring
    · intro t i j
      apply f.injective
      simp only [map_mul, hz]
      ring
  · rintro ⟨c, hc, y, hy⟩
    have hp : 0 < f c := by simpa using hf hc
    refine ⟨fun i => Real.sqrt (f c) * f (y i), ?_⟩
    intro i j
    rw [hy i j, map_mul, map_mul, ← Real.sq_sqrt hp.le]
    ring

def weightedSq (c : K) (x y : V → K) (i j : V) : K :=
  (x i - x j)^2 + c * (y i - y j)^2

/-- Polarization reconstruction, retaining the weight in the coefficient field. -/
theorem table_from_weighted (D : V → V → K) (a : V) (x y : V → K)
    (c : K) (hdiag : ∀ i, D i i = 0)
    (hfac : ∀ i j, (D a i + D a j - D i j) / 2 - x i * x j =
      c * (y i * y j)) :
    ∀ i j, weightedSq c x y i j = D i j := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hm (i j : V) : D a i + D a j - D i j =
      2 * (x i * x j + c * (y i * y j)) := by
    have h := congrArg (fun z : K => z * 2) (sub_eq_iff_eq_add.mp (hfac i j))
    rw [div_mul_cancel₀ _ h2] at h
    linear_combination h
  intro i j
  have hi := hm i i
  have hj := hm j j
  have hij := hm i j
  rw [hdiag i] at hi
  rw [hdiag j] at hj
  apply (mul_left_cancel₀ h2)
  unfold weightedSq
  linear_combination -hi - hj + 2 * hij

/-- A normalized real distance table with entries in K has an exact
positive diagonal quadratic-form model with both marks and weight in K.
There is no need to adjoin a square root to represent the profile. -/
theorem normalized_real_table_descends (f : K →+* ℝ) (hf : StrictMono f)
    (D : V → V → K) (a b : V) (P : V → Fin 2 → ℝ)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (ht : ∀ i j, f (D i j) = (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2) :
    ∃ c : K, 0 < c ∧ ∃ y : V → K, ∀ i j,
      weightedSq c (fun i => (1 + D a i - D b i) / 2) y i j = D i j := by
  let x : V → K := fun i => (1 + D a i - D b i) / 2
  let G : V → V → K := fun i j => (D a i + D a j - D i j) / 2 - x i * x j
  have hx (i : V) : f (x i) = P i 0 := by
    simp [x, map_div₀, ht, ha0, ha1, hb0, hb1] <;> ring
  have hG (i j : V) : f (G i j) = P i 1 * P j 1 := by
    simp [G, map_div₀, hx, ht, ha0, ha1] <;> ring
  obtain ⟨c, hc, y, hy⟩ := (real_factor_iff_weighted f hf G).mp
    ⟨fun i => P i 1, hG⟩
  have hd (i : V) : D i i = 0 := by
    apply f.injective
    simp [ht]
  exact ⟨c, hc, y, table_from_weighted D a x y c hd hy⟩

/-- Distinctness is detected by the positive weighted metric over K itself. -/
theorem weighted_zero_iff (c : K) (hc : 0 < c) (x y : V → K) (i j : V) :
    weightedSq c x y i j = 0 ↔ x i = x j ∧ y i = y j := by
  constructor
  · intro h
    unfold weightedSq at h
    have h₁ : 0 ≤ (x i - x j)^2 := sq_nonneg _
    have h₂ : 0 ≤ c * (y i - y j)^2 := mul_nonneg hc.le (sq_nonneg _)
    have h₃ : (x i - x j)^2 = 0 := by linarith
    have h₄ : c * (y i - y j)^2 = 0 := by linarith
    have h₅ : (y i - y j)^2 = 0 := (mul_eq_zero.mp h₄).resolve_left hc.ne'
    rw [pow_two] at h₃ h₅
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₃).elim id id),
      sub_eq_zero.mp ((mul_eq_zero.mp h₅).elim id id)⟩
  · rintro ⟨hx, hy⟩
    simp [weightedSq, hx, hy]

end
end Erdos132.WeightedGramDescent

#print axioms Erdos132.WeightedGramDescent.weighted_iff_consistent
#print axioms Erdos132.WeightedGramDescent.real_factor_iff_weighted
#print axioms Erdos132.WeightedGramDescent.table_from_weighted
#print axioms Erdos132.WeightedGramDescent.normalized_real_table_descends
#print axioms Erdos132.WeightedGramDescent.weighted_zero_iff
