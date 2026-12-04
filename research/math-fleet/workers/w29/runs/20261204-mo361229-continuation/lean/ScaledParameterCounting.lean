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
