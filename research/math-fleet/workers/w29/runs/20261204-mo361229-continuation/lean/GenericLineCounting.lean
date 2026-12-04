import OMAStatements.S_mo_361229
namespace ProfiniteDomain.PointBounds

def lineCoordinates {K : Type*} [CommRing K] {n : ℕ}
    (a b : Fin n → K) (t : K) : Fin (n + 1) → K :=
  Fin.cons t (fun i => a i + b i * t)

theorem lineCoordinates_recover {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin (n + 1) → K) (b : Fin n → K) :
    lineCoordinates (fun i => x i.succ - b i * x 0) b (x 0) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [lineCoordinates]

noncomputable def lineIncidenceEquiv {K : Type*} [CommRing K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (Σ c : (Fin n → K) × (Fin n → K),
      {z : K × K // P (lineCoordinates c.1 c.2 z.1, z.2)}) ≃
    ({z : (Fin (n + 1) → K) × K // P z} × (Fin n → K)) where
  toFun v := (⟨(lineCoordinates v.1.1 v.1.2 v.2.1.1, v.2.1.2), v.2.2⟩, v.1.2)
  invFun v :=
    ⟨((fun i => v.1.1.1 i.succ - v.2 i * v.1.1.1 0), v.2),
      ⟨(v.1.1.1 0, v.1.1.2), by
        simpa only [lineCoordinates_recover] using v.1.2⟩⟩
  left_inv v := by
    rcases v with ⟨⟨a, b⟩, ⟨⟨t, y⟩, h⟩⟩
    have ha : (fun i => lineCoordinates a b t i.succ -
        b i * lineCoordinates a b t 0) = a := by
      funext i
      simp [lineCoordinates]
    refine Sigma.ext (Prod.ext ha rfl) ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro z
      change P (lineCoordinates
        (fun i => lineCoordinates a b t i.succ - b i * lineCoordinates a b t 0)
          b z.1, z.2) ↔ P (lineCoordinates a b z.1, z.2)
      rw [ha]
    · rfl
  right_inv v := by
    rcases v with ⟨⟨⟨x, y⟩, h⟩, b⟩
    simp only [lineCoordinates_recover]

theorem sum_card_lineFibers {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (∑ c : (Fin n → K) × (Fin n → K),
      Nat.card {z : K × K // P (lineCoordinates c.1 c.2 z.1, z.2)}) =
    Nat.card {z : (Fin (n + 1) → K) × K // P z} * Nat.card K ^ n := by
  rw [← Nat.card_sigma, Nat.card_congr (lineIncidenceEquiv P),
    Nat.card_prod, Nat.card_fun, Nat.card_fin]

theorem sum_error_le_good_bad {I : Type*} [Fintype I]
    (bad : Finset I) (N : I → ℝ) (q E D : ℝ)
    (hE : 0 ≤ E)
    (good : ∀ i, i ∉ bad → |N i - q| ≤ E)
    (exceptional : ∀ i ∈ bad, |N i - q| ≤ D) :
    |(∑ i, N i) - Fintype.card I * q| ≤
      Fintype.card I * E + bad.card * D := by
  classical
  have hb : (∑ i ∈ bad, |N i - q|) ≤ bad.card * D := by
    calc
      _ ≤ ∑ i ∈ bad, D := Finset.sum_le_sum exceptional
      _ = _ := by simp
  have hg : (∑ i ∈ badᶜ, |N i - q|) ≤ (badᶜ.card : ℝ) * E := by
    calc
      _ ≤ ∑ i ∈ badᶜ, E := Finset.sum_le_sum fun i hi =>
        good i (Finset.mem_compl.mp hi)
      _ = _ := by simp
  have hcard : (badᶜ.card : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Finset.card_le_univ (s := badᶜ)
  calc
    _ = |∑ i, (N i - q)| := by simp [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |N i - q| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ bad, |N i - q|) + ∑ i ∈ badᶜ, |N i - q| := by
      rw [Finset.sum_add_sum_compl]
    _ ≤ bad.card * D + (badᶜ.card : ℝ) * E := add_le_add hb hg
    _ ≤ Fintype.card I * E + bad.card * D := by
      nlinarith [mul_le_mul_of_nonneg_right hcard hE]

theorem relative_error_of_incidence
    (N L q B ε δ D : ℝ) (hL : 0 < L) (hq : 0 < q) (hD : 0 ≤ D)
    (hB : B ≤ δ * L ^ 2)
    (bound : |N * L - L ^ 2 * q| ≤ L ^ 2 * (ε * q) + B * (D * q)) :
    |N / (L * q) - 1| ≤ ε + D * δ := by
  have hLq : 0 < L * q := mul_pos hL hq
  have hfactor : N * L - L ^ 2 * q = (N - L * q) * L := by ring
  rw [hfactor, abs_mul, abs_of_pos hL] at bound
  have hm := mul_le_mul_of_nonneg_right hB (mul_nonneg hD hq.le)
  have hs : |N - L * q| * L ≤ ((ε + D * δ) * (L * q)) * L := by
    calc
      _ ≤ L ^ 2 * (ε * q) + (δ * L ^ 2) * (D * q) :=
        bound.trans (add_le_add le_rfl hm)
      _ = _ := by ring
  have hr : |N - L * q| ≤ (ε + D * δ) * (L * q) := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hL
    nlinarith [hs]
  calc
    _ = |N - L * q| / (L * q) := by
      rw [div_sub_one hLq.ne', abs_div, abs_of_pos hLq]
    _ ≤ ε + D * δ := (div_le_iff₀ hLq).mpr hr
end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.sum_card_lineFibers

#print axioms ProfiniteDomain.PointBounds.sum_error_le_good_bad

#print axioms ProfiniteDomain.PointBounds.relative_error_of_incidence
