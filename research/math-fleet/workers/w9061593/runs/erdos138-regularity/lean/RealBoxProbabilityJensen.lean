import AllGenuineBoxDiagonalAverage

open Finset
open scoped BigOperators ComplexConjugate

namespace E138Regularity.Higher

/-- Explicit real mixed box average on the original simultaneous endpoint pairs. -/
noncomputable def realBox {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℝ) : ℝ :=
  𝔼 e : (Fin m → X) × (Fin m → X), ∏ v, F v (endpointTuple v e.1 e.2)

private theorem iterate_conj_real (n : ℕ) (r : ℝ) :
    ((fun z : ℂ => conj z)^[n]) (r : ℂ) = (r : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Complex.conj_ofReal]

theorem realBox_complex_embedding {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℝ) :
    (endpointBoxAverage (fun v x => (F v x : ℂ))).re = realBox F := by
  unfold endpointBoxAverage realBox
  rw [Complex.re_expect]
  apply Finset.expect_congr rfl
  intro e _
  unfold boxVertexProduct
  rw [signed_product_as_univ]
  simp only [iterate_conj_real,← Complex.ofReal_prod,Complex.ofReal_re]

theorem actual_mixed_real_box_bound {X : Type*} [Fintype X] {k : ℕ}
    (F : (Fin (k+1) → Bool) → (Fin (k+1) → X) → ℝ) :
    realBox F ≤ 𝔼 v : Fin (k+1) → Bool, realBox (fun _ : Fin (k+1) → Bool => F v) := by
  have bound := box_average_all_diagonals (fun v x => (F v x : ℂ))
  simpa only [realBox_complex_embedding] using bound

/-- A single marginal of the true independent vertex labels. It is valid for an
arbitrary finite probability vector; no denominator, positivity cutoff or division is used. -/
theorem finite_vertex_marginal {V Ω : Type*} [Fintype V] [Fintype Ω]
    (w : Ω → ℝ) (total : ∑ o, w o = 1) (v : V) (g : Ω → ℝ) :
    ∑ z : V → Ω, (∏ i, w (z i))*g (z v) = ∑ o, w o*g o := by
  classical
  let factor (i : V) (o : Ω) := w o * (if i=v then g o else 1)
  have join (z : V → Ω) : (∏ i, w (z i))*g (z v) = ∏ i, factor i (z i) := by
    simp [factor,Finset.prod_mul_distrib]
  rw [show (fun z : V → Ω => (∏ i, w (z i))*g (z v)) = fun z => ∏ i, factor i (z i) from funext join]
  rw [← Fintype.prod_sum]
  have row (i : V) : ∑ o, factor i o = if i=v then ∑ o, w o*g o else 1 := by
    by_cases h : i=v
    · simp [factor,h]
    · simp [factor,h,total]
  simp [row]

/-- Weighted Jensen for the genuine real diagonal box, in every positive dimension.
The left side uses the pointwise mean function; the right side uses one common outcome
for every vertex of each complete box. -/
theorem real_box_probability_jensen {X Ω : Type*} [Fintype X] [Fintype Ω] (k : ℕ)
    (w : Ω → ℝ) (nonneg : ∀ o, 0 ≤ w o) (total : ∑ o, w o = 1)
    (g : Ω → (Fin (k+1) → X) → ℝ) :
    realBox (fun _ : Fin (k+1) → Bool => fun x => ∑ o, w o*g o x) ≤
      ∑ o, w o * realBox (fun _ : Fin (k+1) → Bool => g o) := by
  classical
  let V := Fin (k+1) → Bool
  let W (z : V → Ω) := ∏ v, w (z v)
  let C (o : Ω) := realBox (fun _ : V => g o)
  have pos (z : V → Ω) : 0 ≤ W z := Finset.prod_nonneg fun v _ => nonneg (z v)
  have expansion (e : (Fin (k+1) → X) × (Fin (k+1) → X)) :
      (∏ v : V, ∑ o, w o*g o (endpointTuple v e.1 e.2)) =
        ∑ z : V → Ω, W z * ∏ v, g (z v) (endpointTuple v e.1 e.2) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z _
    exact Finset.prod_mul_distrib
  calc
    _ = ∑ z : V → Ω, W z * realBox (fun v : V => g (z v)) := by
      unfold realBox
      simp_rw [expansion]
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact (Finset.mul_expect _ _ _).symm
    _ ≤ ∑ z : V → Ω, W z * (𝔼 v : V, C (z v)) := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left (actual_mixed_real_box_bound (fun v : V => g (z v))) (pos z)
    _ = 𝔼 v : V, ∑ z : V → Ω, W z * C (z v) := by
      simp_rw [Finset.mul_expect]
      rw [Finset.expect_sum_comm]
    _ = _ := by
      have marginal (v : V) : ∑ z : V → Ω, W z*C (z v) = ∑ o, w o*C o :=
        finite_vertex_marginal w total v C
      simp only [marginal,Fintype.expect_const,C]

end E138Regularity.Higher
