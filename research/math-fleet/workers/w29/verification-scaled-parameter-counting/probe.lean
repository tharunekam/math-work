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

namespace ProfiniteDomain.PointBounds

open scoped Classical
noncomputable section

/-- The Schwartz--Zippel grid bound with an arbitrary finite variable index. -/
theorem schwartzZippel_fintype_card_lower_bound
    {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι R} (hp : p ≠ 0)
    (S : ι → Finset R) (q : ℕ) (hq : 0 < q)
    (hS : ∀ i, q ≤ (S i).card) :
    ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x p = 0)).card /
      (∏ i, ((S i).card : ℚ≥0)) ≤ (∑ i, (p.degreeOf i : ℚ≥0)) / q := by
  let e := Fintype.equivFin ι
  let p' := MvPolynomial.rename e p
  let S' : Fin (Fintype.card ι) → Finset R := fun j => S (e.symm j)
  let E : (ι → R) ≃ (Fin (Fintype.card ι) → R) :=
    { toFun := fun x j => x (e.symm j)
      invFun := fun y i => y (e i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro y; funext j; simp }
  have hp' : p' ≠ 0 := by
    intro h
    apply hp
    apply MvPolynomial.rename_injective e e.injective
    simpa only [map_zero] using h
  have heval (x : ι → R) :
      MvPolynomial.eval (E x) p' = MvPolynomial.eval x p := by
    simp only [p', MvPolynomial.eval_rename]
    have hx : E x ∘ e = x := by
      funext i
      exact congrArg x (e.symm_apply_apply i)
    rw [hx]
  have hgrid (x : ι → R) :
      x ∈ Fintype.piFinset S ↔ E x ∈ Fintype.piFinset S' := by
    simp only [Fintype.mem_piFinset]
    constructor
    · intro h j
      exact h (e.symm j)
    · intro h i
      have hi := h (e i)
      change x (e.symm (e i)) ∈ S (e.symm (e i)) at hi
      simpa only [Equiv.symm_apply_apply] using hi
  have hz :
      ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x p = 0)).card =
      ((Fintype.piFinset S').filter (fun x => MvPolynomial.eval x p' = 0)).card := by
    apply Finset.card_equiv E
    intro x
    simp only [Finset.mem_filter, heval, ← hgrid]
  have hprod : (∏ j, ((S' j).card : ℚ≥0)) = ∏ i, ((S i).card : ℚ≥0) := by
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  have hdeg : (∑ j, (p'.degreeOf j : ℚ≥0)) = ∑ i, (p.degreeOf i : ℚ≥0) := by
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro j
    congr 1
    simpa only [p', Equiv.apply_symm_apply] using
      MvPolynomial.degreeOf_rename_of_injective (p := p) e.injective (e.symm j)
  have h := schwartzZippel_of_card_lower_bound hp' S' q hq (fun j => hS (e.symm j))
  rwa [← hz, hprod, hdeg] at h

abbrev ScaledLineParameters (F : Type*) [Field F] (n : ℕ) :=
  (Fin n → Fˣ) × ((Fin n → F) × (Fin n → F))

/-- Bertini coordinates are ordered (denominator, slope, intercept). -/
def scaledParameterVector {F : Type*} [Field F] {n : ℕ}
    (v : ScaledLineParameters F n) : (Fin n × Fin 3) → F :=
  fun i => ![(v.1 i.1 : F), v.2.2 i.1, v.2.1 i.1] i.2

def scaledParameterCoordinateSet (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (i : Fin n × Fin 3) : Finset F :=
  if i.2 = 0 then Finset.univ.erase 0 else Finset.univ

theorem scaledParameterVector_mem {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (v : ScaledLineParameters F n) :
    scaledParameterVector v ∈ Fintype.piFinset (scaledParameterCoordinateSet F n) := by
  apply Fintype.mem_piFinset.mpr
  rintro ⟨i, j⟩
  fin_cases j <;> simp [scaledParameterVector, scaledParameterCoordinateSet, Units.ne_zero]

/-- Exact parametrization of the mixed product grid, including nonzero denominators. -/
def scaledParameterEquiv (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ScaledLineParameters F n ≃
      {p : (Fin n × Fin 3) → F //
        p ∈ Fintype.piFinset (scaledParameterCoordinateSet F n)} where
  toFun v := ⟨scaledParameterVector v, scaledParameterVector_mem v⟩
  invFun p :=
    ((fun i => Units.mk0 (p.1 (i, 0)) (by
      have h := Fintype.mem_piFinset.mp p.2 (i, 0)
      simpa [scaledParameterCoordinateSet] using h)),
      (fun i => p.1 (i, 2)), (fun i => p.1 (i, 1)))
  left_inv v := by
    rcases v with ⟨c, a, b⟩
    apply Prod.ext
    · funext i
      apply Units.ext
      rfl
    · exact Prod.ext rfl rfl
  right_inv p := by
    apply Subtype.ext
    funext ij
    rcases ij with ⟨i, j⟩
    fin_cases j <;> rfl

/-- A nonzero polynomial cuts out at most degree-sum/(q-1) of the scaled line parameters. -/
theorem scaledParameter_bad_fraction
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0) :
    ((Finset.univ.filter fun v : ScaledLineParameters F n =>
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card : ℝ) /
      Fintype.card (ScaledLineParameters F n) ≤
      (∑ i, (B.degreeOf i : ℝ)) / ((Fintype.card F : ℝ) - 1) := by
  let BF := B.map (algebraMap k F)
  let S := scaledParameterCoordinateSet F n
  let e := scaledParameterEquiv F n
  have hBF : BF ≠ 0 := by
    intro h
    apply hB
    apply MvPolynomial.map_injective (algebraMap k F) (algebraMap k F).injective
    simpa only [map_zero] using h
  have hdegree (i : Fin n × Fin 3) : BF.degreeOf i = B.degreeOf i := by
    simp only [BF, MvPolynomial.degreeOf_def,
      MvPolynomial.degrees_map_of_injective B (algebraMap k F).injective]
  have htotal : Fintype.card (ScaledLineParameters F n) = ∏ i, (S i).card := by
    calc
      _ = Fintype.card {p : (Fin n × Fin 3) → F // p ∈ Fintype.piFinset S} :=
        Fintype.card_congr e
      _ = _ := by rw [Fintype.card_coe, Fintype.card_piFinset]
  have hbad :
      (Finset.univ.filter fun v : ScaledLineParameters F n =>
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card =
      ((Fintype.piFinset S).filter (fun p => MvPolynomial.eval p BF = 0)).card := by
    refine Finset.card_bij (fun v _ => scaledParameterVector v) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨scaledParameterVector_mem v, ?_⟩
      simpa only [BF, MvPolynomial.eval_map] using (Finset.mem_filter.mp hv).2
    · intro v hv w hw h
      exact e.injective (Subtype.ext h)
    · intro p hp
      let v := e.symm ⟨p, (Finset.mem_filter.mp hp).1⟩
      have hv : scaledParameterVector v = p :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p, (Finset.mem_filter.mp hp).1⟩)
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv⟩
      rw [hv]
      simpa only [BF, MvPolynomial.eval_map] using (Finset.mem_filter.mp hp).2
  have hq : 0 < Fintype.card F - 1 := by
    rw [← Fintype.card_units]
    exact Fintype.card_pos
  have hS (i : Fin n × Fin 3) : Fintype.card F - 1 ≤ (S i).card := by
    by_cases h : i.2 = 0
    · simp [S, scaledParameterCoordinateSet, h]
    · simpa [S, scaledParameterCoordinateSet, h] using
        Nat.sub_le (Fintype.card F) 1
  have hz := schwartzZippel_fintype_card_lower_bound hBF S (Fintype.card F - 1) hq hS
  have hprod : (∏ i, ((S i).card : ℚ≥0)) =
      (Fintype.card (ScaledLineParameters F n) : ℚ≥0) := by
    exact_mod_cast htotal.symm
  rw [← hbad, hprod] at hz
  simp_rw [hdegree] at hz
  have hpQ : (0 : ℚ≥0) < Fintype.card (ScaledLineParameters F n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ScaledLineParameters F n))
  have hqQ : (0 : ℚ≥0) < (Fintype.card F - 1 : ℕ) := by exact_mod_cast hq
  have hcross := (div_le_div_iff₀ hpQ hqQ).mp hz
  have hr :
      ((Finset.univ.filter fun v : ScaledLineParameters F n =>
          MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card : ℝ) /
        Fintype.card (ScaledLineParameters F n) ≤
        (∑ i, (B.degreeOf i : ℝ)) / (Fintype.card F - 1 : ℕ) := by
    have hpR : (0 : ℝ) < Fintype.card (ScaledLineParameters F n) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ScaledLineParameters F n))
    have hqR : (0 : ℝ) < (Fintype.card F - 1 : ℕ) := by exact_mod_cast hq
    apply (div_le_div_iff₀ hpR hqR).mpr
    exact_mod_cast hcross
  simpa only [Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos),
    Nat.cast_one] using hr

end
end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.schwartzZippel_fintype_card_lower_bound
#print axioms ProfiniteDomain.PointBounds.scaledParameterEquiv
#print axioms ProfiniteDomain.PointBounds.scaledParameter_bad_fraction
