import OMAStatements.S_mo_361229

namespace ProfiniteDomain.PointBounds

/-- The actual generic-line family, retaining nonzero denominator parameters. -/
def scaledLineCoordinates {K : Type*} [Field K] {n : ℕ}
    (c : Fin n → Kˣ) (a b : Fin n → K) (t : K) : Fin (n + 1) → K :=
  Fin.cons t (fun i => (a i + b i * t) / (c i : K))

theorem scaledLineCoordinates_recover {K : Type*} [Field K] {n : ℕ}
    (x : Fin (n + 1) → K) (c : Fin n → Kˣ) (b : Fin n → K) :
    scaledLineCoordinates c (fun i => (c i : K) * x i.succ - b i * x 0) b (x 0) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [scaledLineCoordinates, Fin.cons_succ]
    field_simp [Units.ne_zero] <;> ring

/-- Every point lies on exactly one line for each choice of denominators and slopes. -/
noncomputable def scaledLineIncidenceEquiv {K : Type*} [Field K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (Σ v : (Fin n → Kˣ) × ((Fin n → K) × (Fin n → K)),
      {z : K × K // P (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}) ≃
    ({z : (Fin (n + 1) → K) × K // P z} × ((Fin n → Kˣ) × (Fin n → K))) where
  toFun v :=
    (⟨(scaledLineCoordinates v.1.1 v.1.2.1 v.1.2.2 v.2.1.1, v.2.1.2), v.2.2⟩,
      (v.1.1, v.1.2.2))
  invFun v :=
    ⟨(v.2.1, ((fun i => (v.2.1 i : K) * v.1.1.1 i.succ -
        v.2.2 i * v.1.1.1 0), v.2.2)),
      ⟨(v.1.1.1 0, v.1.1.2), by
        simpa only [scaledLineCoordinates_recover] using v.1.2⟩⟩
  left_inv v := by
    rcases v with ⟨⟨c, a, b⟩, ⟨⟨t, y⟩, h⟩⟩
    have ha : (fun i => (c i : K) * scaledLineCoordinates c a b t i.succ -
        b i * scaledLineCoordinates c a b t 0) = a := by
      funext i
      simp only [scaledLineCoordinates, Fin.cons_succ, Fin.cons_zero]
      field_simp [Units.ne_zero] <;> ring
    refine Sigma.ext (Prod.ext rfl (Prod.ext ha rfl)) ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro z
      change P (scaledLineCoordinates c
        (fun i => (c i : K) * scaledLineCoordinates c a b t i.succ -
          b i * scaledLineCoordinates c a b t 0) b z.1, z.2) ↔
        P (scaledLineCoordinates c a b z.1, z.2)
      rw [ha]
    · rfl
  right_inv v := by
    rcases v with ⟨⟨⟨x, y⟩, h⟩, c, b⟩
    simp only [scaledLineCoordinates_recover]

open scoped Classical in
theorem sum_card_scaledLineFibers {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (∑ v : (Fin n → Kˣ) × ((Fin n → K) × (Fin n → K)),
      Nat.card {z : K × K // P (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}) =
    Nat.card {z : (Fin (n + 1) → K) × K // P z} *
      (Nat.card Kˣ ^ n * Nat.card K ^ n) := by
  rw [← Nat.card_sigma, Nat.card_congr (scaledLineIncidenceEquiv P),
    Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin]

/-- Incidence normalization with separate base size A and incidence multiplicity L. -/
theorem relative_error_of_general_incidence
    (N A L q B ε δ D : ℝ) (hA : 0 < A) (hL : 0 < L) (hq : 0 < q) (hD : 0 ≤ D)
    (hB : B ≤ δ * (A * L))
    (bound : |N * L - (A * L) * q| ≤ (A * L) * (ε * q) + B * (D * q)) :
    |N / (A * q) - 1| ≤ ε + D * δ := by
  have hAq : 0 < A * q := mul_pos hA hq
  have hfactor : N * L - (A * L) * q = (N - A * q) * L := by ring
  rw [hfactor, abs_mul, abs_of_pos hL] at bound
  have hm := mul_le_mul_of_nonneg_right hB (mul_nonneg hD hq.le)
  have hs : |N - A * q| * L ≤ ((ε + D * δ) * (A * q)) * L := by
    calc
      _ ≤ (A * L) * (ε * q) + (δ * (A * L)) * (D * q) :=
        bound.trans (add_le_add le_rfl hm)
      _ = _ := by ring
  have hr : |N - A * q| ≤ (ε + D * δ) * (A * q) := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hL
    nlinarith [hs]
  calc
    _ = |N - A * q| / (A * q) := by
      rw [div_sub_one hAq.ne', abs_div, abs_of_pos hAq]
    _ ≤ ε + D * δ := (div_le_iff₀ hAq).mpr hr

/-- A uniform lower bound on coordinate-set sizes controls the exceptional fraction.
For denominator coordinates take nonzero elements, and for other coordinates take the full field. -/
theorem schwartzZippel_of_card_lower_bound {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Fin n → Finset R) (q : ℕ) (hq : 0 < q)
    (hS : ∀ i, q ≤ (S i).card) :
    ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x p = 0)).card /
      (∏ i, ((S i).card : ℚ≥0)) ≤ (∑ i, (p.degreeOf i : ℚ≥0)) / q := by
  classical
  have hq' : (0 : ℚ≥0) < q := by exact_mod_cast hq
  calc
    _ ≤ ∑ i, (p.degreeOf i / (S i).card : ℚ≥0) :=
      MvPolynomial.schwartz_zippel_sum_degreeOf hp S
    _ ≤ ∑ i, (p.degreeOf i / q : ℚ≥0) := by
      apply Finset.sum_le_sum
      intro i hi
      exact div_le_div_of_nonneg_left (by positivity) hq' (by exact_mod_cast hS i)
    _ = _ := by rw [Finset.sum_div]

end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.sum_card_scaledLineFibers
#print axioms ProfiniteDomain.PointBounds.relative_error_of_general_incidence
#print axioms ProfiniteDomain.PointBounds.schwartzZippel_of_card_lower_bound
