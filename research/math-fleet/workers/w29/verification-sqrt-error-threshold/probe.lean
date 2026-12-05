import OMAStatements.S_mo_361229
-- Portions adapted from AxiomMath/Stacks at 012108f61d7f92a6ffc35ec3f263b6da5d438125 (Apache-2.0).

section
section CurveSource01
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial.Bivariate
variable {R : Type*} [CommRing R]
def WeightedDegreeLE (w n : ℕ) (g : R[X][Y]) : Prop :=
  ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n
namespace WeightedDegreeLE
variable {w n n' : ℕ} {g h : R[X][Y]}
theorem zero : WeightedDegreeLE w n (0 : R[X][Y]) := fun j hj => absurd (by simp) hj
theorem mono (hg : WeightedDegreeLE w n g) (hn : n ≤ n') : WeightedDegreeLE w n' g :=
  fun j hj => (hg j hj).trans hn
theorem add (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g + h) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hgj : g.coeff j = 0
  · rw [hgj, zero_add] at hj ⊢; exact hh j hj
  by_cases hhj : h.coeff j = 0
  · rw [hhj, add_zero] at hj ⊢; exact hg j hj
  have := natDegree_add_le (g.coeff j) (h.coeff j)
  have h1 := hg j hgj
  have h2 := hh j hhj
  omega
theorem neg (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (-g) := by
  intro j hj
  rw [coeff_neg, natDegree_neg]
  exact hg j (by simpa using hj)
theorem sub (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hh.neg
theorem C_mul_X_pow {a : R[X]} {j : ℕ} (ha : a.natDegree + w * j ≤ n) :
    WeightedDegreeLE w n (C a * X ^ j) := by
  intro j' hj'
  rw [coeff_C_mul_X_pow] at hj' ⊢
  split_ifs at hj' ⊢ with h
  · subst h; exact ha
  · exact absurd rfl hj'
theorem C {a : R[X]} (ha : a.natDegree ≤ n) : WeightedDegreeLE w n (C a : R[X][Y]) := by
  simpa using C_mul_X_pow (w := w) (j := 0) (a := a) (by simpa using ha)
theorem smul (hg : WeightedDegreeLE w n g) (c : R) : WeightedDegreeLE w n (c • g) := by
  intro j hj
  rw [coeff_smul] at hj ⊢
  exact (Nat.add_le_add_right (natDegree_smul_le c _) _).trans (hg j fun h => by simp [h] at hj)
theorem sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, WeightedDegreeLE w n (f i)) : WeightedDegreeLE w n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem mul (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n' h) :
    WeightedDegreeLE w (n + n') (g * h) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j, g.coeff x.1 * h.coeff x.2 ≠ 0 →
      (g.coeff x.1 * h.coeff x.2).natDegree + w * j ≤ n + n' := by
    intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := hg x.1 (left_ne_zero_of_mul hne)
    have h2 := hh x.2 (right_ne_zero_of_mul hne)
    have : w * j = w * x.1 + w * x.2 := by rw [← mul_add, hx']
    have := natDegree_mul_le (p := g.coeff x.1) (q := h.coeff x.2)
    omega
  obtain ⟨x₀, hx₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have := key x₀ hx₀ hne₀
  refine (Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ (n := n + n' - w * j)
    fun x hx => ?_) _).trans (by omega)
  by_cases hne : g.coeff x.1 * h.coeff x.2 = 0
  · simp [hne]
  have := key x hx hne
  omega
theorem one : WeightedDegreeLE w n (1 : R[X][Y]) := by
  simpa using C (w := w) (n := n) (a := (1 : R[X])) (by simp)
theorem pow (hg : WeightedDegreeLE w n g) (k : ℕ) : WeightedDegreeLE w (k * n) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg
theorem derivative (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivative g) := by
  intro j hj
  rw [coeff_derivative] at hj ⊢
  have hgj : g.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
  have := hg (j + 1) hgj
  have h2 := natDegree_mul_le (p := g.coeff (j + 1)) (q := ((j : R[X]) + 1))
  have h3 : ((j : R[X]) + 1).natDegree = 0 := by
    rw [show ((j : R[X]) + 1) = ((j + 1 : ℕ) : R[X]) by push_cast; ring, natDegree_natCast]
  have : w * j ≤ w * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  omega
theorem coeff_natDegree_le (hg : WeightedDegreeLE w n g) (j : ℕ) : (g.coeff j).natDegree ≤ n := by
  by_cases hj : g.coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (hg j hj)
theorem modByMonic {Ψ : R[X][Y]} (hΨ : Ψ.Monic) (hΨw : WeightedDegreeLE w (w * Ψ.natDegree) Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (g %ₘ Ψ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  by_cases hΨ0 : Ψ.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hΨ hΨ0, modByMonic_one]; exact zero
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
  by_cases hlt : g.natDegree < Ψ.natDegree
  · rwa [(modByMonic_eq_self_iff hΨ).mpr ((degree_le_natDegree).trans_lt
      (by rwa [degree_eq_natDegree hΨ.ne_zero, Nat.cast_lt]))]
  push Not at hlt
  have hg0 : g ≠ 0 := by rintro rfl; simp at hlt; omega
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hlcdeg : g.leadingCoeff.natDegree + w * g.natDegree ≤ n := hg _ hlc
  set a := g.natDegree - Ψ.natDegree
  have ha : a + Ψ.natDegree = g.natDegree := Nat.sub_add_cancel hlt
  set t := Polynomial.C g.leadingCoeff * X ^ a * Ψ
  have hlct : (Polynomial.C g.leadingCoeff * X ^ a).leadingCoeff * Ψ.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have htdeg : t.natDegree = g.natDegree := by
    simp only [t]; rw [natDegree_mul' hlct, natDegree_C_mul_X_pow _ _ hlc, ha]
  have htlc : t.leadingCoeff = g.leadingCoeff := by
    simp only [t]; rw [leadingCoeff_mul' hlct, leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have ht : WeightedDegreeLE w n t := by
    have h1 : WeightedDegreeLE w (g.leadingCoeff.natDegree + w * a)
        (Polynomial.C g.leadingCoeff * X ^ a) := C_mul_X_pow le_rfl
    refine (h1.mul hΨw).mono ?_
    have : w * a + w * Ψ.natDegree = w * g.natDegree := by rw [← mul_add, ha]
    omega
  have hdvd : Ψ ∣ g - (g - t) := ⟨Polynomial.C g.leadingCoeff * X ^ a, by simp only [t]; ring⟩
  rw [modByMonic_eq_of_dvd_sub hΨ hdvd]
  by_cases hz : g - t = 0
  · rw [hz, zero_modByMonic]; exact zero
  have ht0 : t ≠ 0 := fun h => hlc (by rw [← htlc, h, leadingCoeff_zero])
  have hdeg : (g - t).natDegree < g.natDegree := by
    refine (natDegree_lt_iff_degree_lt hz).mpr ?_
    refine (degree_eq_natDegree hg0).symm ▸ degree_sub_lt ?_ hg0 htlc.symm
    rw [degree_eq_natDegree hg0, degree_eq_natDegree ht0, htdeg]
  exact ih _ (hd ▸ hdeg) (hg.sub ht) rfl
end WeightedDegreeLE
noncomputable def monomialXY (ij : ℕ × ℕ) : R[X][Y] := Polynomial.C (X ^ ij.1) * X ^ ij.2
theorem coeff_coeff_monomialXY (ij : ℕ × ℕ) (i j : ℕ) :
    ((monomialXY ij : R[X][Y]).coeff j).coeff i = if ij = (i, j) then 1 else 0 := by
  obtain ⟨i', j'⟩ := ij
  simp only [monomialXY, coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj; simp [coeff_X_pow, eq_comm]
  · simp [hj, Ne.symm hj]
theorem WeightedDegreeLE.monomialXY {w n : ℕ} {ij : ℕ × ℕ} (h : ij.1 + w * ij.2 ≤ n) :
    WeightedDegreeLE w n (monomialXY ij : R[X][Y]) :=
  WeightedDegreeLE.C_mul_X_pow ((Nat.add_le_add_right (natDegree_X_pow_le _) _).trans h)
theorem mem_span_monomialXY_of_natDegree_lt {K : Type*} [Field K] [DecidableEq K[X][Y]]
    {g : K[X][Y]} {m N : ℕ} (hm : g.natDegree < m) (hN : ∀ j, (g.coeff j).natDegree ≤ N) :
    g ∈ Submodule.span K
      (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) :
        Finset K[X][Y]) : Set K[X][Y]) := by
  rw [as_sum_range' g m hm]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, as_sum_range' (g.coeff j) (N + 1) (Nat.lt_succ_of_le (hN j)),
    map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc,
    show (Polynomial.C (Polynomial.C ((g.coeff j).coeff i)) : K[X][Y]) =
      algebraMap K K[X][Y] ((g.coeff j).coeff i) from rfl, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
end Polynomial.Bivariate
end CurveSource01
section CurveSource02
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial
theorem natDegree_det_le_card_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R[X]) {D : ℕ} (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (M (σ i) i).natDegree) D
    fun i _ => h _ _
  rwa [Finset.card_univ, smul_eq_mul] at this
theorem natDegree_resultant_le_add_mul {R : Type*} [CommRing R] (f g : R[X][Y]) (m n : ℕ)
    {D : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (resultant f g m n).natDegree ≤ (m + n) * D := by
  refine (natDegree_det_le_card_mul (D := D) _ fun i j => ?_).trans (by simp)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]
end Polynomial
namespace Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem map_evalRingHom_eq_zero_iff {h : K[X][Y]} {a : K} :
    h.map (evalRingHom a) = 0 ↔ C (X - C a) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [dvd_iff_isRoot]
theorem map_evalRingHom_ne_zero_or {f g : K[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g) (a : K) :
    f.map (evalRingHom a) ≠ 0 ∨ g.map (evalRingHom a) ≠ 0 := by
  by_contra! h
  rw [map_evalRingHom_eq_zero_iff, map_evalRingHom_eq_zero_iff] at h
  have hu : ¬ IsUnit (C (X - C a) : K[X][Y]) := mt isUnit_C.mp (not_isUnit_X_sub_C a)
  obtain ⟨u, hu'⟩ := (hf.dvd_iff.mp h.1).resolve_left hu
  exact hfg (Units.mul_right_dvd.mp (hu' ▸ h.2))
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)
theorem card_le_card_mul_of_fibres [DecidableEq K] (A : Finset K) (T : Finset (K × K))
    (h : K → K[X]) {D : ℕ} (hA : ∀ P ∈ T, P.1 ∈ A ∧ h P.1 ≠ 0 ∧ (h P.1).IsRoot P.2)
    (hD : ∀ a ∈ A, (h a).natDegree ≤ D) : T.card ≤ A.card * D := by
  classical
  have hT : T ⊆ A.biUnion fun a => {a} ×ˢ (h a).roots.toFinset := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hA P hP
    exact Finset.mem_biUnion.mpr ⟨P.1, h1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Multiset.mem_toFinset.mpr ((mem_roots h2).mpr h3)⟩⟩
  refine (Finset.card_le_card hT).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul A _ D fun a ha => ?_
  rw [Finset.card_product, Finset.card_singleton, one_mul]
  exact card_roots_toFinset_le _ (hD a ha)
end Polynomial.Bivariate
namespace Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem resultant_ne_zero_of_irreducible_of_not_dvd {f g : K[X][Y]} (hf : Irreducible f)
    (hpos : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let L := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] L) := IsFractionRing.injective _ _
  have hprim : f.IsPrimitive := hf.isPrimitive hpos
  have hfL : Irreducible (f.map (algebraMap K[X] L)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hcop : IsCoprime (f.map (algebraMap K[X] L)) (g.map (algebraMap K[X] L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).mpr
      (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr)
  have hres := mt resultant_eq_zero_iff.mp (fun h => h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])
theorem card_le_of_evalEval_eq_zero_of_not_dvd [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hfg : ¬ f ∣ g) {D : ℕ} (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D) (hfn : f.natDegree ≤ D) (hgn : g.natDegree ≤ D)
    (T : Finset (K × K)) (hT : ∀ P ∈ T, f.evalEval P.1 P.2 = 0 ∧ g.evalEval P.1 P.2 = 0) :
    T.card ≤ 2 * D ^ 3 := by
  by_cases h0 : f.natDegree = 0
  · obtain ⟨p, rfl⟩ : ∃ p, f = C p := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    have hp0 : p ≠ 0 := C_ne_zero.mp hf.ne_zero
    refine (card_le_card_mul_of_fibres p.roots.toFinset T (fun a => g.map (evalRingHom a))
      (D := D) (fun P hP => ?_) (fun a _ => natDegree_map_le.trans hgn)).trans ?_
    · have h1 : p.eval P.1 = 0 := by simpa [evalEval_C] using (hT P hP).1
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr h1),
        (map_evalRingHom_ne_zero_or hf hfg P.1).resolve_left (not_not.mpr (by simp [h1])), ?_⟩
      simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).2
    · have hp : p.natDegree ≤ D := by simpa using hfD 0
      calc p.roots.toFinset.card * D ≤ D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hp)
        _ ≤ 2 * D ^ 3 := by
            rcases Nat.eq_zero_or_pos D with rfl | hD
            · simp
            · nlinarith [Nat.one_le_pow 1 D hD]
  · have hr := resultant_ne_zero_of_irreducible_of_not_dvd hf h0 hfg
    obtain ⟨u, v, -, -, huv⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine (card_le_card_mul_of_fibres (resultant f g).roots.toFinset T
      (fun a => f.map (evalRingHom a)) (D := D) (fun P hP => ?_)
      (fun a _ => natDegree_map_le.trans hfn)).trans ?_
    · have h1 : (resultant f g).eval P.1 = 0 := by
        simpa [evalEval_add, evalEval_mul, evalEval_C, (hT P hP).1, (hT P hP).2] using
          (congrArg (evalEval P.1 P.2) huv).symm
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hr).mpr h1), fun hz => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := (map_evalRingHom_eq_zero_iff).mp hz
        have hw0 : w ≠ 0 := by rintro rfl; exact hf.ne_zero (by simpa using hw)
        apply h0
        rw [hw, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero _)) hw0, natDegree_C, zero_add]
        exact natDegree_eq_zero_of_isUnit
          ((hf.isUnit_or_isUnit hw).resolve_left (mt isUnit_C.mp (not_isUnit_X_sub_C _)))
      · simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).1
    · have hdeg : (resultant f g).natDegree ≤ (D + D) * D :=
        (natDegree_resultant_le_add_mul f g _ _ hfD hgD).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add hfn hgn))
      calc (resultant f g).roots.toFinset.card * D ≤ (D + D) * D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hdeg)
        _ = 2 * D ^ 3 := by ring
end Polynomial.Bivariate
namespace Polynomial.Bivariate
variable {R : Type*} [CommRing R]
theorem eval_equivMvPolynomial (f : R[X][Y]) (p : Fin 2 → R) :
    MvPolynomial.eval p (equivMvPolynomial R f) = f.evalEval (p 0) (p 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, evalEval_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C]
theorem coeff_equivMvPolynomial (f : R[X][Y]) (i j : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (equivMvPolynomial R f) =
      (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      have hmon : equivMvPolynomial R (monomial n (monomial m c)) =
          MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) c := by
        simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial, coeff_monomial]
      by_cases hn : n = j
      · subst hn
        rw [if_pos rfl, coeff_monomial]
        by_cases hm : m = i
        · simp [hm]
        · rw [if_neg, if_neg hm]
          intro h
          exact hm (by simpa using congrArg (· 0) h)
      · rw [if_neg hn, coeff_zero, if_neg]
        intro h
        exact hn (by simpa using congrArg (· 1) h)
theorem natDegree_coeff_add_le_totalDegree (f : R[X][Y]) (j : ℕ) (hj : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (equivMvPolynomial R f).totalDegree := by
  have h := coeff_equivMvPolynomial f (f.coeff j).natDegree j
  rw [coeff_natDegree] at h
  have hne : MvPolynomial.coeff (Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j)
      (equivMvPolynomial R f) ≠ 0 := by
    rw [h]
    exact leadingCoeff_ne_zero.mpr hj
  simpa [Finsupp.sum_add_index, Finsupp.sum_single_index] using
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
theorem natDegree_le_totalDegree (f : R[X][Y]) :
    f.natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (Nat.le_add_left _ _).trans
      (natDegree_coeff_add_le_totalDegree f _ (leadingCoeff_ne_zero.mpr hf))
end Polynomial.Bivariate
namespace MvPolynomial
open Polynomial.Bivariate
variable {K : Type*} [Field K]
end MvPolynomial
end CurveSource02
section CurveSource03
open Polynomial
open scoped Polynomial.Bivariate
namespace MvPolynomial
section PthPower
variable {σ R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]
theorem dvd_of_forall_pderiv_eq_zero {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
  classical
  by_contra hp
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr fun h0 => hp (h0 ▸ dvd_zero p)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
    eq_comm, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact (mem_support_iff.mp hm) hc
  · rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hmi,
      CharP.cast_eq_zero_iff R p] at hc
    exact hp hc
theorem exists_pow_eq_of_forall_pderiv_eq_zero [Fact p.Prime] [PerfectRing R p]
    {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0) : ∃ g : MvPolynomial σ R, g ^ p = f := by
  classical
  set g' : MvPolynomial σ R := ∑ m ∈ f.support,
    monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m) (coeff m f)
  have hg' : expand p g' = f := by
    conv_rhs => rw [← support_sum_monomial_coeff f]
    simp only [g', map_sum, expand_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m := by
      ext i
      simp [Nat.mul_div_cancel' (dvd_of_forall_pderiv_eq_zero p h hm i)]
    rw [hm']
  refine ⟨map ((frobeniusEquiv R p).symm : R →+* R) g', ?_⟩
  have : (frobenius R p).comp ((frobeniusEquiv R p).symm : R →+* R) = RingHom.id R := by
    ext x; exact frobenius_apply_frobeniusEquiv_symm R p x
  rw [← map_frobenius_expand p, ← map_expand, map_map, this, map_id, hg']
end PthPower
section Shear
variable {R : Type*} [CommRing R]
noncomputable def shear (a : R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + C a * X 1, X 1]) (aeval ![X 0 - C a * X 1, X 1])
    (by ext i : 1; fin_cases i <;> simp) (by ext i : 1; fin_cases i <;> simp)
theorem shear_apply (a : R) (f : MvPolynomial (Fin 2) R) :
    shear a f = aeval ![X 0 + C a * X 1, X 1] f := rfl
theorem eval_shear (a : R) (f : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    eval x (shear a f) = eval ![x 0 + a * x 1, x 1] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, hp]; fin_cases n <;> simp [shear_apply]
theorem map_shear {S : Type*} [CommRing S] (φ : R →+* S) (a : R) (f : MvPolynomial (Fin 2) R) :
    map φ (shear a f) = shear (φ a) (map φ f) := by
  rw [shear_apply, shear_apply, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  refine congrArg (fun s => bind₁ s (map φ f)) (_root_.funext fun i => ?_)
  fin_cases i <;> simp
theorem pderiv_one_shear (a : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 1 (shear a f) = shear a (C a * pderiv 0 f + pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    fin_cases n <;> simp [shear_apply] <;> ring
theorem isHomogeneous_shear (a : R) {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shear a f).IsHomogeneous n := by
  have h := hf.aeval (![X 0 + C a * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).add ((isHomogeneous_C _ a).mul (isHomogeneous_X R 1))
    · simpa using isHomogeneous_X R 1
  rw [shear_apply]
  simpa [one_mul] using h
theorem totalDegree_shear_le (a : R) (f : MvPolynomial (Fin 2) R) :
    (shear a f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
theorem eval_aeval_X_one (a : R) (G : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, 1] G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply,
    show (fun i => Polynomial.aeval a (![Polynomial.X, 1] i)) = ![a, 1] from by
      funext i; fin_cases i <;> simp]
  rfl
theorem IsHomogeneous.coeff_single_one_eq_eval {G : MvPolynomial (Fin 2) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : coeff (Finsupp.single 1 d) G = eval ![0, 1] G := by
  conv_lhs => rw [← Polynomial.homogenize_eq_of_isHomogeneous hG rfl]
  rw [Polynomial.coeff_homogenize]
  simp only [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Finsupp.single_eq_same,
    zero_add, if_true, Polynomial.coeff_zero_eq_eval_zero, eval_aeval_X_one]
theorem coeff_single_one_shear (a : R) (f : MvPolynomial (Fin 2) R) (d : ℕ) :
    coeff (Finsupp.single 1 d) (shear a f) = eval ![a, 1] (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, coeff_sum, Finset.sum_eq_single d]
  · rw [(isHomogeneous_shear a (homogeneousComponent_isHomogeneous d f)).coeff_single_one_eq_eval,
      eval_shear]
    simp
  · intro i _ hid
    refine (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).coeff_eq_zero ?_
    simpa using Ne.symm hid
  · intro hd'
    rw [homogeneousComponent_eq_zero d f (by simpa [Nat.lt_succ_iff] using hd'), map_zero,
      coeff_zero]
end Shear
end MvPolynomial
namespace Polynomial.Bivariate
variable {R : Type*} [CommRing R]
theorem equivMvPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (q : R[X][Y]) :
    equivMvPolynomial S (q.map (mapRingHom φ)) =
      MvPolynomial.map φ (equivMvPolynomial R q) := by
  ext m
  obtain ⟨i, j, rfl⟩ : ∃ i j, m = Finsupp.single 0 i + Finsupp.single 1 j :=
    ⟨m 0, m 1, by ext k; fin_cases k <;> simp⟩
  rw [coeff_equivMvPolynomial, MvPolynomial.coeff_map, coeff_equivMvPolynomial]
  simp [Polynomial.coeff_map]
end Polynomial.Bivariate
namespace MvPolynomial
open Polynomial.Bivariate
theorem exists_monic_normalization {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F)
    (hf : Irreducible (f.map (algebraMap F (AlgebraicClosure F))))
    (hq : f.totalDegree + 1 < Fintype.card F) :
    ∃ g : F[X][X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree = f.totalDegree ∧
      Polynomial.Bivariate.WeightedDegreeLE 1 g.natDegree g ∧ derivative g ≠ 0 ∧
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
      {p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard =
        {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
  classical
  set φ := algebraMap F (AlgebraicClosure F)
  have hpd : pderiv 0 f ≠ 0 ∨ pderiv 1 f ≠ 0 := by
    by_contra! h
    obtain ⟨p, _⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p (f := f)
      (fun i => by fin_cases i; exacts [h.1, h.2])
    rw [← hg, map_pow] at hf
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one hf
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : F, ∀ a, a ≠ a₀ → C a * pderiv 0 f + pderiv 1 f ≠ 0 := by
    by_cases hex : ∃ a₀ : F, C a₀ * pderiv 0 f + pderiv 1 f = 0
    · obtain ⟨a₀, h₀⟩ := hex
      refine ⟨a₀, fun a ha h => ?_⟩
      have h₁ : C (a - a₀) * pderiv 0 f = 0 := by
        rw [C_sub]; linear_combination h - h₀
      rcases mul_eq_zero.mp h₁ with h₂ | h₂
      · exact ha (sub_eq_zero.mp (C_eq_zero.mp h₂))
      · rw [h₂, mul_zero, zero_add] at h₀
        exact hpd.elim (· h₂) (· h₀)
    · exact ⟨0, fun a _ h => hex ⟨a, h⟩⟩
  set d := f.totalDegree with hd
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by rw [h, map_zero])
  have hd0 : d ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, map_C] at hf
    by_cases hb : φ (coeff 0 f) = 0
    · exact hf.ne_zero (by rw [hb, map_zero])
    · exact hf.not_isUnit ((isUnit_iff_ne_zero.mpr hb).map C)
  set H := homogeneousComponent d f
  have hH : H.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hH0 : H ≠ 0 := by
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0)
      fun s => s.sum fun _ e => e
    intro h
    have := congrArg (coeff m) h
    rw [coeff_homogeneousComponent, if_pos (show m.degree = d from hmd.symm),
      coeff_zero] at this
    exact mem_support_iff.mp hm this
  set P : Polynomial F := aeval ![Polynomial.X, 1] H
  have hP0 : P ≠ 0 := fun h => hH0 <| by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hH h, Polynomial.homogenize_zero]
  have hPd : P.natDegree ≤ d :=
    (aeval_natDegree_le (n := 1) H hH.totalDegree_le _ fun i => by fin_cases i <;> simp).trans
      (by rw [mul_one])
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert a₀ P.roots.toFinset) (t := Finset.univ) <| by
      rw [Finset.card_univ]
      refine lt_of_le_of_lt ((Finset.card_insert_le _ _).trans ?_) hq
      exact Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hPd)) 1
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
    Polynomial.IsRoot.def, eval_aeval_X_one] at ha
  obtain ⟨haa₀, hc⟩ := ha
  set c := eval ![a, 1] H
  set f' := shear a f
  set E := equivMvPolynomial F
  set g' : F[X][X] := E.symm f'
  have hEg' : E g' = f' := E.apply_symm_apply f'
  have htd : (E g').totalDegree ≤ d := hEg' ▸ totalDegree_shear_le a f
  have hcoeff : ∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ d := fun j hj =>
    (natDegree_coeff_add_le_totalDegree g' j hj).trans htd
  have hlead : g'.coeff d = Polynomial.C c := by
    ext i
    rw [← coeff_equivMvPolynomial g' i d, Polynomial.coeff_C]
    split_ifs with hi
    · rw [hi, Finsupp.single_zero, zero_add, hEg', coeff_single_one_shear]
    · by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans htd
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl] at this
      omega
  have hnat' : g'.natDegree = d := by
    exact le_antisymm ((natDegree_le_totalDegree g').trans htd)
      (le_natDegree_of_ne_zero (by rw [hlead]; exact Polynomial.C_ne_zero.mpr hc))
  have hder' : derivative g' ≠ 0 := by
    intro h
    have := pderiv_one_equivMvPolynomial g'
    rw [h, map_zero, hEg', pderiv_one_shear] at this
    exact ha₀ a haa₀ ((shear a).injective (this.trans (map_zero _).symm))
  have hu : (Polynomial.C c⁻¹ : F[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero hc)
  set g : F[X][X] := Polynomial.C (Polynomial.C c⁻¹) * g'
  have hnat : g.natDegree = d := by rw [Polynomial.natDegree_C_mul hu, hnat']
  have hEg : E g = C c⁻¹ * f' := by
    rw [map_mul, hEg', equivMvPolynomial_C_C]
  have hev : ∀ x y : F, g.evalEval x y = c⁻¹ * eval ![x + a * y, y] f := by
    intro x y
    have := eval_equivMvPolynomial g ![x, y]
    rw [hEg, map_mul, eval_C, eval_shear] at this
    simpa using this.symm
  refine ⟨g, ?_, by omega, hnat, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul, hlead,
      ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  · intro j hj
    rw [Polynomial.coeff_C_mul] at hj ⊢
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), hnat, one_mul]
    exact hcoeff j (right_ne_zero_of_mul hj)
  · rw [Polynomial.derivative_C_mul]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hder'
  · have hmap : equivMvPolynomial (AlgebraicClosure F) (g.map (mapRingHom φ)) =
        C (φ c⁻¹) * shear (φ a) (map φ f) := by
      rw [equivMvPolynomial_map, hEg, map_mul, map_C, map_shear]
    rw [← (equivMvPolynomial (AlgebraicClosure F)).symm_apply_apply (g.map (mapRingHom φ)), hmap,
      MulEquiv.irreducible_iff, irreducible_isUnit_mul
        ((isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr (inv_ne_zero hc))).map C),
      MulEquiv.irreducible_iff]
    exact hf
  · have hinj : Function.Injective fun P : F × F => ![P.1 + a * P.2, P.2] := by
      intro P Q h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext (by simpa [h1] using h0) h1
    have hset : {p : Fin 2 → F | eval p f = 0} =
        (fun P : F × F => ![P.1 + a * P.2, P.2]) '' {P : F × F | g.evalEval P.1 P.2 = 0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_image, hev, mul_eq_zero, inv_eq_zero, hc, false_or]
      have hp : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
      constructor
      · intro h
        exact ⟨(p 0 - a * p 1, p 1), by simpa [hp] using h, by simpa using hp⟩
      · rintro ⟨P, hP, rfl⟩
        exact hP
    rw [hset, Set.ncard_image_of_injective _ hinj]
end MvPolynomial
end CurveSource03
section CurveSource04
open Polynomial Finset Nat
noncomputable section
namespace Polynomial
namespace GaloisResolvent
variable (m : ℕ)
abbrev CoeffRing := MvPolynomial (Fin m) ℤ
abbrev RootRing := MvPolynomial (Fin m) (CoeffRing m)
def t (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∑ i, MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X (π i)
theorem rename_t (e π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename e (t m π) = t m (e * π) := by
  simp [t, map_sum, Equiv.Perm.mul_apply]
def Φ : (RootRing m)[X] := ∏ π : Equiv.Perm (Fin m), (X - C (t m π))
def Δ : RootRing m := ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ univ.erase π, (t m π - t m π')
def R (τ : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∑ π : Equiv.Perm (Fin m), C (t m (π * τ) * ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ,
    (t m ρ - t m ρ')) * ∏ π' ∈ univ.erase π, (X - C (t m π'))
theorem prod_erase_mul_left {M : Type*} [CommMonoid M] (e π : Equiv.Perm (Fin m))
    (F : Equiv.Perm (Fin m) → M) :
    ∏ ρ ∈ univ.erase (e * π), F ρ = ∏ ρ ∈ univ.erase π, F (e * ρ) := by
  refine Finset.prod_nbij' (e⁻¹ * ·) (e * ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (by rw [← h]; group)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (mul_left_cancel h)
  · simp
  · simp
  · simp
def discOff (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ, (t m ρ - t m ρ')
def lagNum (π : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∏ π' ∈ univ.erase π, (X - C (t m π'))
theorem rename_discOff (e π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename e (discOff m π) = discOff m (e * π) := by
  simp only [discOff, map_prod, map_sub, rename_t]
  rw [prod_erase_mul_left]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [prod_erase_mul_left]
theorem map_rename_lagNum (e π : Equiv.Perm (Fin m)) :
    (lagNum m π).map (MvPolynomial.rename e).toRingHom = lagNum m (e * π) := by
  simp only [lagNum, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_t]
  rw [prod_erase_mul_left]
theorem map_rename_Φ (e : Equiv.Perm (Fin m)) :
    (Φ m).map (MvPolynomial.rename e).toRingHom = Φ m := by
  simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ (fun _ => rfl)
theorem rename_Δ (e : Equiv.Perm (Fin m)) : MvPolynomial.rename e (Δ m) = Δ m := by
  simp only [Δ, map_prod, map_sub, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ fun π => (prod_erase_mul_left m e π
    (fun π' => t m (e * π) - t m π')).symm
theorem R_eq (τ : Equiv.Perm (Fin m)) :
    R m τ = ∑ π, C (t m (π * τ) * discOff m π) * lagNum m π := rfl
theorem map_rename_R (e τ : Equiv.Perm (Fin m)) :
    (R m τ).map (MvPolynomial.rename e).toRingHom = R m τ := by
  rw [R_eq, Polynomial.map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun π => ?_
  rw [Polynomial.map_mul, map_C, map_rename_lagNum]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, rename_t,
    rename_discOff, Equiv.coe_mulLeft, mul_assoc]
theorem isSymmetric_coeff_Φ (k : ℕ) : (Φ m |>.coeff k).IsSymmetric := fun e => by
  have := congrArg (fun P => P.coeff k) (map_rename_Φ m e)
  simpa using this
theorem isSymmetric_Δ : (Δ m).IsSymmetric := rename_Δ m
theorem isSymmetric_coeff_R (τ : Equiv.Perm (Fin m)) (k : ℕ) : ((R m τ).coeff k).IsSymmetric :=
  fun e => by
    have := congrArg (fun P => P.coeff k) (map_rename_R m e τ)
    simpa using this
def desym (s : RootRing m) (hs : s.IsSymmetric) : MvPolynomial (Fin m) (CoeffRing m) :=
  (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩
theorem aeval_desym (s : RootRing m) (hs : s.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) (CoeffRing m) (i + 1))
      (desym m s hs) = s := by
  rw [← MvPolynomial.esymmAlgHom_apply]
  show ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m))
    ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩)).val = s
  rw [AlgEquiv.apply_symm_apply]
variable {m} {A B : Type*} [CommRing A] [CommRing B]
def κ (f : A[X]) : MvPolynomial (Fin m) (CoeffRing m) →+* MvPolynomial (Fin m) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (Int.castRingHom A))
    (fun j : Fin m => MvPolynomial.C ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))))
def evalRoot (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) : RootRing m →+* B :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (Int.castRingHom B) fun i => ψ (c i)) b
theorem evalRoot_t (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) (π : Equiv.Perm (Fin m)) :
    evalRoot ψ c b (t m π) = ∑ i, ψ (c i) * b (π i) := by
  simp [evalRoot, t]
theorem eval₂_esymm {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
    (g : R →+* S) (b : σ → S) (n : ℕ) :
    MvPolynomial.eval₂ g b (MvPolynomial.esymm σ R n) = (univ.val.map b).esymm n := by
  simp_rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X, Finset.esymm_map_val]
theorem map_eval_κ_desym (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (s : RootRing m) (hs : s.IsSymmetric) :
    ψ (MvPolynomial.eval c (κ f (desym m s hs))) = evalRoot ψ c b s := by
  conv_rhs => rw [← aeval_desym m s hs]
  generalize desym m s hs = P
  have hγ : ∀ r : CoeffRing m, ψ (MvPolynomial.eval₂ (Int.castRingHom A) c r) =
      MvPolynomial.eval₂ (Int.castRingHom B) (fun i => ψ (c i)) r := by
    intro r
    rw [MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hvieta : ∀ j : Fin m, ψ ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))) =
      (univ.val.map b).esymm ((j : ℕ) + 1) := by
    intro j
    have hcoeff := congrArg (fun P => P.coeff (m - ((j : ℕ) + 1))) hb
    simp only [coeff_map] at hcoeff
    rw [Finset.prod_eq_multiset_prod] at hcoeff
    rw [show (univ.val.map fun i => X - C (b i)) = (univ.val.map b).map (fun t => X - C t) by
      rw [Multiset.map_map]; rfl] at hcoeff
    rw [Multiset.prod_X_sub_C_coeff _ (by simp)] at hcoeff
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcoeff
    have hk : m - (m - ((j : ℕ) + 1)) = (j : ℕ) + 1 := by omega
    rw [hk] at hcoeff
    rw [map_mul, hcoeff, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  induction P using MvPolynomial.induction_on with
  | C a => simpa [κ, evalRoot] using hγ a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    congr 1
    simp only [κ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_C, evalRoot,
      MvPolynomial.coe_eval₂Hom, eval₂_esymm, hvieta]
variable (m) in
theorem monic_Φ : (Φ m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
variable (m) in
theorem natDegree_Φ : (Φ m).natDegree = m ! := by
  rw [Φ, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp [Fintype.card_perm]
variable (m) in
theorem natDegree_R_le (τ : Equiv.Perm (Fin m)) : (R m τ).natDegree ≤ m ! := by
  rw [R_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun π _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [lagNum, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact Nat.sub_le _ _
variable (m) in
theorem Δ_eq_mul_discOff (π : Equiv.Perm (Fin m)) :
    Δ m = (∏ π' ∈ univ.erase π, (t m π - t m π')) * discOff m π := by
  rw [Δ, discOff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ π)]
variable (m) in
theorem eval_R (τ π : Equiv.Perm (Fin m)) : (R m τ).eval (t m π) = Δ m * t m (π * τ) := by
  rw [R_eq, eval_finset_sum, Finset.sum_eq_single π]
  · rw [eval_mul, eval_C, lagNum, eval_prod, Δ_eq_mul_discOff m π]
    simp only [eval_sub, eval_X, eval_C]
    ring
  · intro ρ _ hρ
    rw [eval_mul, lagNum, eval_prod, Finset.prod_eq_zero (i := π)
      (Finset.mem_erase.mpr ⟨Ne.symm hρ, Finset.mem_univ π⟩) (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ π) h
def specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) : A[X] :=
  ∑ k ∈ range (m ! + 1), C (MvPolynomial.eval c (κ f (desym m _ (hP k)))) * X ^ k
theorem map_specPoly (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (hdeg : P.natDegree ≤ m !) :
    (specPoly f c P hP).map ψ = P.map (evalRoot ψ c b) := by
  rw [specPoly, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    map_eval_κ_desym f ψ b hb c]
  conv_rhs => rw [(P.map (evalRoot ψ c b)).as_sum_range' (m ! + 1)
    ((natDegree_map_le).trans_lt (Nat.lt_succ_of_le hdeg))]
  simp [coeff_map, C_mul_X_pow_eq_monomial]
private theorem coeff_specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (k : ℕ) :
    (specPoly f c P hP).coeff k =
      if k ∈ range (m ! + 1) then MvPolynomial.eval c (κ f (desym m _ (hP k))) else 0 := by
  simp only [specPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
end GaloisResolvent
open GaloisResolvent
variable {m : ℕ} {A B : Type*} [CommRing A] [CommRing B]
def galoisResolvent (f : A[X]) (c : Fin m → A) : A[X] :=
  specPoly f c (Φ m) (isSymmetric_coeff_Φ m)
variable (m) in
def resolventDiscPoly (f : A[X]) : MvPolynomial (Fin m) A :=
  κ f (desym m (Δ m) (isSymmetric_Δ m))
def resolventDisc (f : A[X]) (c : Fin m → A) : A :=
  MvPolynomial.eval c (resolventDiscPoly m f)
def resolventPerm (f : A[X]) (c : Fin m → A) (τ : Equiv.Perm (Fin m)) : A[X] :=
  specPoly f c (R m τ) (isSymmetric_coeff_R m τ)
def twistedComp (fr : A →+* A) (Ψ : A[X][X]) (R : A[X][X]) (Δ : A[X]) : A[X][X] :=
  ∑ k ∈ Finset.range (Ψ.natDegree + 1), C (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr) * R ^ k
theorem galoisResolvent_spec (f : A[X]) (c : Fin m → A) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) :
    (galoisResolvent f c).map ψ = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, ψ (c i) * b (π i))) ∧
      ψ (resolventDisc f c) = ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ Finset.univ.erase π,
        ((∑ i, ψ (c i) * b (π i)) - ∑ i, ψ (c i) * b (π' i)) ∧
      ∀ τ π : Equiv.Perm (Fin m), ((resolventPerm f c τ).map ψ).eval (∑ i, ψ (c i) * b (π i)) =
        ψ (resolventDisc f c) * ∑ i, ψ (c i) * b ((π * τ) i) := by
  have hΔ : ψ (resolventDisc f c) = evalRoot ψ c b (Δ m) := map_eval_κ_desym f ψ b hb c _ _
  refine ⟨?_, ?_, fun τ π => ?_⟩
  · rw [galoisResolvent, map_specPoly f ψ b hb c _ _ (natDegree_Φ m).le, Φ, Polynomial.map_prod]
    simp [evalRoot_t]
  · rw [hΔ, Δ]; simp [evalRoot_t]
  · rw [resolventPerm, map_specPoly f ψ b hb c _ _ (natDegree_R_le m τ), ← evalRoot_t ψ c b π,
      eval_map, eval₂_at_apply, eval_R, map_mul, hΔ, evalRoot_t]
theorem galoisResolvent_monic (f : A[X]) (c : Fin m → A) : (galoisResolvent f c).Monic := by
  nontriviality A
  have hdeg : (galoisResolvent f c).natDegree ≤ m ! := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [galoisResolvent, coeff_specPoly, if_neg (by simpa using hk)]
  refine monic_of_natDegree_le_of_coeff_eq_one _ hdeg ?_
  rw [galoisResolvent, coeff_specPoly, if_pos (by simp)]
  have h1 : (Φ m).coeff (m !) = 1 := by
    rw [← natDegree_Φ m]; exact monic_Φ m
  have : desym m _ (isSymmetric_coeff_Φ m (m !)) = 1 := by
    rw [show desym m _ (isSymmetric_coeff_Φ m (m !)) = desym m 1 MvPolynomial.IsSymmetric.one
      by simp only [desym, h1]]
    simp only [desym]
    exact (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm.map_one
  rw [this, map_one, map_one]
namespace GaloisResolvent
theorem natDegree_eval₂_le {σ S R : Type*} [CommSemiring S] [CommSemiring R] (g : S →+* R[X])
    (hg : ∀ s, (g s).natDegree = 0) (x : σ → R[X]) (d : ℕ) (hx : ∀ i, (x i).natDegree ≤ d)
    (P : MvPolynomial σ S) : (MvPolynomial.eval₂ g x P).natDegree ≤ P.totalDegree * d := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
  refine (natDegree_mul_le).trans ?_
  rw [hg, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ α.support, (x i ^ α i).natDegree ≤ ∑ i ∈ α.support, α i * d :=
        Finset.sum_le_sum fun i _ => (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hx i))
    _ = (α.sum fun _ e => e) * d := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ P.totalDegree * d := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hα)
theorem natDegree_eval_κ_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R) (d : ℕ)
    (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : MvPolynomial (Fin m) (CoeffRing m)) :
    (MvPolynomial.eval (fun i => C (c i)) (κ f P)).natDegree ≤ P.totalDegree * d := by
  rw [κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  refine natDegree_eval₂_le _ (fun r => ?_) _ d (fun j => ?_) P
  · have : (MvPolynomial.eval fun i => C (c i)) (MvPolynomial.map (Int.castRingHom R[X]) r) =
        C (MvPolynomial.eval₂ (Int.castRingHom R) c r) := by
      rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
      congr 1
    simp only [RingHom.comp_apply]
    rw [this, natDegree_C]
  simp only [Function.comp_apply, MvPolynomial.eval_C]
  refine (natDegree_mul_le).trans ?_
  rw [show ((-1 : R[X]) ^ ((j : ℕ) + 1)) = C ((-1) ^ ((j : ℕ) + 1)) by simp, natDegree_C, zero_add]
  exact hf _
private theorem natDegree_coeff_specPoly_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R)
    (d : ℕ) (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (S : ℕ)
    (hS : ∀ k ∈ range (m ! + 1), (desym m _ (hP k)).totalDegree ≤ S) (k : ℕ) :
    ((specPoly f (fun i => C (c i)) P hP).coeff k).natDegree ≤ S * d := by
  rw [coeff_specPoly]
  split_ifs with hk
  · exact (natDegree_eval_κ_le f c d hf _).trans (Nat.mul_le_mul_right _ (hS k hk))
  · simp
end GaloisResolvent
open GaloisResolvent in
theorem exists_natDegree_resolvent_le (m d : ℕ) : ∃ D : ℕ, ∀ (R : Type*) [CommRing R]
    (f : R[X][X]) (c : Fin m → R), f.Monic → f.natDegree = m → (∀ j, (f.coeff j).natDegree ≤ d) →
      (∀ k, ((galoisResolvent f (fun i => C (c i))).coeff k).natDegree ≤ D) ∧
      (resolventDisc f (fun i => C (c i))).natDegree ≤ D ∧
      ∀ τ, (resolventPerm f (fun i => C (c i)) τ).natDegree ≤ D ∧
        ∀ k, ((resolventPerm f (fun i => C (c i)) τ).coeff k).natDegree ≤ D := by
  classical
  let S₁ := ∑ k ∈ range (m ! + 1), (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree
  let S₂ := (desym m _ (isSymmetric_Δ m)).totalDegree
  let S₃ := ∑ τ : Equiv.Perm (Fin m), ∑ k ∈ range (m ! + 1),
    (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree
  refine ⟨m ! + (S₁ + S₂ + S₃) * d, fun R _ f c _ _ hf =>
    ⟨fun k => ?_, ?_, fun τ => ⟨?_, fun k => ?_⟩⟩⟩
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₁ (fun k hk => ?_) k).trans ?_
    · exact Finset.single_le_sum (f := fun k => (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree)
        (fun _ _ => Nat.zero_le _) hk
    · nlinarith
  · rw [resolventDisc, resolventDiscPoly]
    refine (natDegree_eval_κ_le f c d hf _).trans ?_
    nlinarith
  · rw [resolventPerm, specPoly]
    refine (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hk
    omega
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₃ (fun k hk => ?_) k).trans ?_
    · refine le_trans (Finset.single_le_sum (f := fun k =>
        (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => Nat.zero_le _) hk)
        (Finset.single_le_sum (f := fun τ => ∑ k ∈ range (m ! + 1),
          (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ τ))
    · nlinarith
namespace GaloisResolvent
theorem eval_X_κ_map_C {A : Type*} [CommRing A] (f : A[X])
    (P : MvPolynomial (Fin m) (CoeffRing m)) :
    MvPolynomial.eval MvPolynomial.X (κ (f.map (MvPolynomial.C : A →+* MvPolynomial (Fin m) A)) P) =
      κ f P := by
  rw [κ, κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => by simp)
    simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
    rfl
  · funext j; simp [coeff_map]
theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {g : R →+* S} (hg : Function.Injective g) (p : MvPolynomial σ R) :
    (MvPolynomial.map g p).totalDegree = p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ hg]
end GaloisResolvent
open GaloisResolvent in
theorem exists_resolventDisc_ne_zero {A : Type*} [CommRing A] [IsDomain A] (f : A[X])
    (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap A (FractionRing A))).Separable) (S : Finset A)
    (hS : (m !) ^ 2 < S.card) :
    ∃ c : Fin m → A, (∀ i, c i ∈ S) ∧ resolventDisc f c ≠ 0 := by
  classical
  let K := FractionRing A
  let L := SplittingField (f.map (algebraMap A K))
  let fL := f.map (algebraMap A L)
  have hfL : fL = (f.map (algebraMap A K)).map (algebraMap K L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsplit : Splits fL := hfL ▸ SplittingField.splits _
  have hsepL : fL.Separable := hfL ▸ hsep.map
  have hnodup := nodup_roots hsepL
  have hcard : fL.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      show fL.natDegree = f.natDegree from hf.natDegree_map _, hm]
  let e : fL.roots.toFinset ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using hcard)
  let b : Fin m → L := fun i => (e.symm i : L)
  have hbinj : Function.Injective b := fun i j h => e.symm.injective (Subtype.ext h)
  have hb : fL = ∏ i, (X - C (b i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic (hf.map _)]
    rw [show fL.roots = fL.roots.toFinset.val by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup], ← Finset.prod_eq_multiset_prod,
      ← Finset.prod_coe_sort]
    exact Fintype.prod_equiv e _ _ fun x => by simp [b]
  let A' := MvPolynomial (Fin m) A
  let ψ : A' →+* MvPolynomial (Fin m) L := MvPolynomial.map (algebraMap A L)
  have hAL : Function.Injective (algebraMap A L) := IsScalarTower.algebraMap_eq A K L ▸
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let f' : A'[X] := f.map MvPolynomial.C
  have hb' : f'.map ψ = ∏ i, (X - C (MvPolynomial.C (b i))) := by
    have : f'.map ψ = fL.map MvPolynomial.C := by
      simp only [f', fL, Polynomial.map_map]; congr 1; exact MvPolynomial.map_comp_C _
    rw [this, hb, Polynomial.map_prod]; simp
  have hQ := (galoisResolvent_spec f' MvPolynomial.X ψ _ hb').2.1
  have hQeq : resolventDisc f' MvPolynomial.X = resolventDiscPoly m f := eval_X_κ_map_C f _
  rw [hQeq] at hQ
  have hfac : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ Finset.univ.erase π,
      ((∑ i, ψ (MvPolynomial.X i) * MvPolynomial.C (b (π i))) -
        ∑ i, ψ (MvPolynomial.X i) * MvPolynomial.C (b (π' i))) =
      ∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i := by
    intro π π' _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ψ (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _, map_sub]
    ring
  have hlin : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ Finset.univ.erase π,
      (∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i : MvPolynomial (Fin m) L) ≠ 0 ∧
      (∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i :
        MvPolynomial (Fin m) L).totalDegree ≤ 1 := by
    intro π π' hπ'
    have hne : π' ≠ π := (Finset.mem_erase.mp hπ').1
    obtain ⟨i, hi⟩ : ∃ i, π i ≠ π' i := by
      by_contra! h; exact hne (Equiv.ext fun i => (h i).symm)
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h0
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
        MvPolynomial.coeff_zero, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact hi (hbinj (sub_eq_zero.mp this))
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hQ0 : resolventDiscPoly m f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ
    refine (Finset.prod_ne_zero_iff.mpr fun π _ => Finset.prod_ne_zero_iff.mpr fun π' hπ' => ?_)
      hQ.symm
    rw [hfac π π' hπ']; exact (hlin π π' hπ').1
  have hdeg : (resolventDiscPoly m f).totalDegree < S.card := by
    have hmap : (ψ (resolventDiscPoly m f)).totalDegree = (resolventDiscPoly m f).totalDegree :=
      totalDegree_map_of_injective hAL _
    rw [← hmap, hQ]
    refine lt_of_le_of_lt ?_ hS
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun π _ => ?_).trans (le_of_eq (show ∑ _π : Equiv.Perm (Fin m), m ! =
        (m !) ^ 2 by simp [Fintype.card_perm, sq])))
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun π' hπ' => ?_).trans (show ∑ _π' ∈ univ.erase π, 1 ≤ (m !) by
      simp [Finset.card_erase_of_mem (Finset.mem_univ π), Fintype.card_perm])
    rw [hfac π π' hπ']; exact (hlin π π' hπ').2
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hQ0 S
  by_contra! hall
  have hfilter : ({x ∈ Fintype.piFinset fun _ : Fin m => S |
      MvPolynomial.eval x (resolventDiscPoly m f) = 0} : Finset (Fin m → A)) =
      Fintype.piFinset fun _ => S :=
    Finset.filter_true_of_mem fun x hx => hall x (Fintype.mem_piFinset.mp hx)
  rw [hfilter, Fintype.card_piFinset_const, Nat.cast_pow] at hsz
  have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt hS
  rw [div_self (pow_ne_zero _ hSpos.ne'), le_div_iff₀ hSpos, one_mul] at hsz
  exact absurd hsz (not_le.mpr (mod_cast hdeg))
end Polynomial
end
end CurveSource04
section CurveSource05
open Polynomial Finset Nat
namespace Polynomial
namespace GaloisResolventFactors
theorem card_fixed_conj {n : ℕ} (α ρ : Equiv.Perm (Fin n)) :
    (univ.filter fun i => (ρ⁻¹ * α * ρ) i = i).card = (univ.filter fun i => α i = i).card := by
  refine Finset.card_bij (fun i _ ↦ ρ i) (fun i hi ↦ ?_) (fun i _ j _ h ↦ ρ.injective h)
    (fun j hj ↦ ⟨ρ⁻¹ j, ?_, by simp⟩)
  · have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Equiv.Perm.mul_apply] using congrArg ρ hi'
  · have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, hj']
theorem sum_card_fixed_mul {H : Type*} [Group H] [Fintype H] {n : ℕ} (hn : 0 < n)
    (σ : H →* Equiv.Perm (Fin n)) (htrans : ∀ i j, ∃ h, σ h i = j) (π : Equiv.Perm (Fin n)) :
    ∑ h : H, (univ.filter fun i => (π * σ h) i = i).card = Fintype.card H := by
  classical
  have hfib : ∀ i j, n * (univ.filter fun h : H ↦ σ h i = j).card = Fintype.card H := by
    intro i j
    have hsize : ∀ j', (univ.filter fun h : H ↦ σ h i = j').card =
        (univ.filter fun h : H ↦ σ h i = i).card := by
      intro j'
      obtain ⟨g, hg⟩ := htrans i j'
      refine Finset.card_bij (fun h _ ↦ g⁻¹ * h) (fun h hh ↦ ?_) (fun a _ b _ hab ↦ ?_)
        (fun h hh ↦ ⟨g * h, ?_, by simp⟩)
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', ← hg, map_inv]
        simp [Equiv.Perm.inv_def]
      · simpa using hab
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', hg]
    have htot : ∑ j' : Fin n, (univ.filter fun h : H ↦ σ h i = j').card = Fintype.card H := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := fun h : H ↦ σ h i)
        (fun _ _ ↦ Finset.mem_univ _)]
    simp only [hsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    rw [hsize j, htot]
  have hswap : ∑ h : H, (univ.filter fun i ↦ (π * σ h) i = i).card =
      ∑ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
    congr
  rw [hswap]
  have : ∀ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card = Fintype.card H / n :=
    fun i ↦ by rw [← hfib i (π⁻¹ i), Nat.mul_div_cancel_left _ hn]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h0 := hfib ⟨0, hn⟩ ⟨0, hn⟩
  rw [← h0, Nat.mul_div_cancel_left _ hn]
variable {K : Type*} [Field K]
theorem mem_rootSet_iff_mem_roots_map {F L : Type*} [Field F] [Field L] [Algebra F L]
    (p : F[X]) (x : L) : x ∈ p.rootSet L ↔ x ∈ (p.map (algebraMap F L)).roots := by
  classical
  rw [rootSet_def, Finset.mem_coe, aroots_def, Multiset.mem_toFinset]
theorem exists_roots_labelling {m : ℕ} (f : K[X][X]) (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ e : Fin m ≃ (f.map (algebraMap K[X] (FractionRing K[X]))).rootSet
        (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField,
      f.map (algebraMap K[X] (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField) =
        ∏ i, (X - C (e i : (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField)) := by
  classical
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  have hsplit : Splits (fF.map (algebraMap F L)) := SplittingField.splits fF
  have hfL : f.map (algebraMap K[X] L) = fF.map (algebraMap F L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmon : (f.map (algebraMap K[X] L)).Monic := hf.map _
  have hcard : Fintype.card (fF.rootSet L) = m := by
    rw [card_rootSet_eq_natDegree hsep hsplit, hf.natDegree_map, hm]
  let e : Fin m ≃ fF.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  have hnodup : (fF.map (algebraMap F L)).roots.Nodup := nodup_roots hsep.map
  rw [hfL, hsplit.eq_prod_roots_of_monic ((hf.map (algebraMap K[X] F)).map (algebraMap F L))]
  rw [show (fF.map (algebraMap F L)).roots = (fF.map (algebraMap F L)).roots.toFinset.val by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup], ← Finset.prod_eq_multiset_prod]
  refine (Finset.prod_bij (fun x hx ↦ e.symm ⟨x, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by simpa using congrArg (fun i ↦ ((e i : _) : L)) h)
    (fun i _ ↦ ⟨(e i : L), ?_, by simp⟩) (fun x hx ↦ by simp)).trans rfl
  · exact (mem_rootSet_iff_mem_roots_map fF x).mpr (Multiset.mem_toFinset.mp hx)
  · exact Multiset.mem_toFinset.mpr ((mem_rootSet_iff_mem_roots_map fF _).mp (e i).2)
def TwistedField (F L : Type*) [Field F] [Field L] [Algebra F L] (_tw : F →+* F) : Type _ := L
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Field (TwistedField F L tw) := inferInstanceAs (Field L)
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Algebra F (TwistedField F L tw) := ((algebraMap F L).comp tw).toAlgebra
theorem exists_ringHom_extend {F L : Type*} [Field F] [Field L] [Algebra F L] (p : F[X])
    [IsSplittingField F L p] (tw : F →+* F) (hp : p.map tw = p) :
    ∃ σt : L →+* L, ∀ x, σt (algebraMap F L x) = algebraMap F L (tw x) := by
  have hspl : Splits (p.map (algebraMap F (TwistedField F L tw))) := by
    show Splits (p.map ((algebraMap F L).comp tw))
    rw [← Polynomial.map_map, hp]
    exact IsSplittingField.splits L p
  let l : L →ₐ[F] TwistedField F L tw := IsSplittingField.lift L p hspl
  exact ⟨l.toRingHom, fun x ↦ l.commutes x⟩
end GaloisResolventFactors
open GaloisResolventFactors in
open scoped Classical in
theorem exists_factors_galoisResolvent {K : Type*} [Field K] {m : ℕ} (f : K[X][X])
    (hf : f.Monic) (hm : f.natDegree = m) (hirr : Irreducible f)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (fr : K ≃+* K) (hfr : f.map (mapRingHom (fr : K →+* K)) = f) (c : Fin m → K)
    (hc : ∀ i, fr (c i) = c i) (hΔ : resolventDisc f (fun i => C (c i)) ≠ 0) :
    ∃ 𝒪 : Finset K[X][X], (∀ Ψ ∈ 𝒪, Ψ.Monic ∧ Irreducible Ψ) ∧
      ∏ Ψ ∈ 𝒪, Ψ = galoisResolvent f (fun i => C (c i)) ∧
      ∑ Ψ ∈ 𝒪, (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))).card = m ! ∧
      ∑ Ψ ∈ 𝒪, ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))),
        (Finset.univ.filter fun i => τ i = i).card = m ! := by
  classical
  set c' : Fin m → K[X] := fun i ↦ C (c i)
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  set ψ := algebraMap K[X] L
  have hψ : Function.Injective ψ := by
    rw [show ψ = (algebraMap F L).comp (algebraMap K[X] F) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective K[X] F)
  have : IsGalois F L := IsGalois.of_separable_splitting_field hsep
  have hm0 : 0 < m := by
    rw [← hm]; exact Nat.pos_of_ne_zero fun h ↦ hirr.not_isUnit (by
      rw [eq_one_of_monic_natDegree_zero hf h]; exact isUnit_one)
  obtain ⟨e, hb⟩ := exists_roots_labelling f hf hm hsep
  set b : Fin m → L := fun i ↦ (e i : L)
  have hbinj : Function.Injective b := fun i j h ↦ e.injective (Subtype.ext h)
  have hirrF : Irreducible fF :=
    (hf.irreducible_iff_irreducible_map_fraction_map).mp hirr
  let G := fF.Gal
  have hbroot : ∀ i, b i ∈ fF.rootSet L := fun i ↦ (e i).2
  let σ : G →* Equiv.Perm (Fin m) :=
    (Equiv.permCongrHom e.symm).toMonoidHom.comp (MulAction.toPermHom G (fF.rootSet L))
  have hσ : ∀ g i, b (σ g i) = g (b i) := fun g i ↦ by
    simp [σ, b, Equiv.permCongrHom_coe, Equiv.permCongr_apply]; rfl
  have hσinj : Function.Injective σ := by
    intro g g' h
    refine Gal.ext fF fun x hx ↦ ?_
    have h1 := hσ g (e.symm ⟨x, hx⟩)
    have h2 := hσ g' (e.symm ⟨x, hx⟩)
    simp only [b, Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, h]
  have hroot : ∀ i, Polynomial.aeval (b i) fF = 0 := fun i ↦
    (Polynomial.mem_rootSet.mp (hbroot i)).2
  have htrans : ∀ i j, ∃ g, σ g i = j := by
    intro i j
    have hi := minpoly.eq_of_irreducible hirrF (hroot i)
    have hj := minpoly.eq_of_irreducible hirrF (hroot j)
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp (hj.symm.trans hi)
    exact ⟨g, hbinj ((hσ g i).trans hg)⟩
  let t : Equiv.Perm (Fin m) → L := fun π ↦ ∑ i, ψ (c' i) * b (π i)
  have hgψ : ∀ (g : G) (x : K[X]), g (ψ x) = ψ x := fun g x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L]; exact g.commutes _
  have htg : ∀ (g : G) π, g (t π) = t (σ g * π) := fun g π ↦ by
    simp only [t, map_sum, map_mul, hgψ, Equiv.Perm.mul_apply, hσ]
  have hΔψ : ψ (resolventDisc f c') ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]; exact fun h0 ↦ hΔ (hψ h0)
  have htinj : Function.Injective t := by
    intro π π' h
    by_contra hne
    have hspec := (galoisResolvent_spec f c' ψ b hb).2.1
    rw [hspec] at hΔψ
    exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hΔψ π (Finset.mem_univ _)) π'
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)) (sub_eq_zero.mpr h)
  have hΦ : (galoisResolvent f c').map ψ = ∏ π, (X - C (t π)) :=
    (galoisResolvent_spec f c' ψ b hb).1
  let frX : K[X] ≃+* K[X] := Polynomial.mapEquiv fr
  let frF : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv frX
  have hfrF : ∀ x : K[X], frF (algebraMap K[X] F x) = algebraMap K[X] F (frX x) :=
    fun x ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap frX x
  have hfF : fF.map (frF : F →+* F) = fF := by
    simp only [fF, Polynomial.map_map]
    have : (frF : F →+* F).comp (algebraMap K[X] F) =
        (algebraMap K[X] F).comp (frX : K[X] →+* K[X]) :=
      RingHom.ext hfrF
    rw [this, ← Polynomial.map_map]
    congr 1
  obtain ⟨σt, hσtF⟩ := exists_ringHom_extend (L := L) fF (frF : F →+* F) hfF
  have hσtψ : ∀ x : K[X], σt (ψ x) = ψ (frX x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L, hσtF]
    show algebraMap F L (frF (algebraMap K[X] F x)) = _
    rw [hfrF, ← IsScalarTower.algebraMap_apply]
  have hσtroot : ∀ i, σt (b i) ∈ fF.rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨(hf.map _).ne_zero, ?_⟩
    have h0 := hroot i
    rw [Polynomial.aeval_def] at h0 ⊢
    have hcomp : σt.comp (algebraMap F L) = (algebraMap F L).comp (frF : F →+* F) :=
      RingHom.ext hσtF
    have := congrArg σt h0
    rwa [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hfF] at this
  have hπinj : Function.Injective fun i ↦ e.symm ⟨σt (b i), hσtroot i⟩ := by
    intro i j h
    have := congrArg (fun x ↦ ((e x : fF.rootSet L) : L)) h
    simp only [Equiv.apply_symm_apply] at this
    exact hbinj (σt.injective this)
  let πσ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hπinj)
  have hσtb : ∀ i, σt (b i) = b (πσ i) := fun i ↦ by
    simp [πσ, b, Equiv.ofBijective_apply]
  have hσtt : ∀ π, σt (t π) = t (πσ * π) := fun π ↦ by
    simp only [t, map_sum, map_mul, hσtψ, hσtb, Equiv.Perm.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    simp [frX, c', hc]
  have hΦmon : (galoisResolvent f c').Monic := galoisResolvent_monic f c'
  have hint : ∀ π, IsIntegral K[X] (t π) := fun π ↦ ⟨_, hΦmon, by
    rw [← Polynomial.eval_map, hΦ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ π) (by simp)⟩
  have : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  let Ψ : Equiv.Perm (Fin m) → K[X][X] := fun π ↦ minpoly K[X] (t π)
  have hΨmon : ∀ π, (Ψ π).Monic := fun π ↦ minpoly.monic (hint π)
  have hΨirr : ∀ π, Irreducible (Ψ π) := fun π ↦
    (minpoly.prime_of_isIntegrallyClosed (hint π)).irreducible
  have hΨF : ∀ π, (Ψ π).map (algebraMap K[X] F) = minpoly F (t π) := fun π ↦
    (minpoly.isIntegrallyClosed_eq_field_fractions' F (hint π)).symm
  have hΨL : ∀ π, (Ψ π).map ψ = ∏ g : G, (X - C (t (σ g * π))) := by
    intro π
    set P : L[X] := ∏ g : G, (X - C (t (σ g * π)))
    have hPmon : P.Monic := monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C _
    have hN : (Ψ π).map ψ = (minpoly F (t π)).map (algebraMap F L) := by
      rw [← hΨF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hNmon : ((Ψ π).map ψ).Monic := (hΨmon π).map ψ
    have hinjG : Function.Injective fun g : G ↦ t (σ g * π) := fun g g' h ↦
      hσinj (mul_right_cancel (htinj h))
    have hdvd : P ∣ (Ψ π).map ψ := by
      have hle : (Finset.univ.val.map fun g : G ↦ t (σ g * π)) ≤ ((Ψ π).map ψ).roots := by
        refine (Multiset.le_iff_subset (Multiset.Nodup.map hinjG Finset.univ.nodup)).mpr ?_
        intro x hx
        obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp hx
        rw [mem_roots hNmon.ne_zero, IsRoot, hN, ← htg, eval_map, ← aeval_def]
        rw [show (g : L ≃ₐ[F] L) (t π) = (g : L ≃ₐ[F] L).toAlgHom (t π) from rfl,
          aeval_algHom_apply, minpoly.aeval, map_zero]
      have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hNmon.ne_zero _).mpr hle
      rwa [Multiset.map_map] at this
    have hfix : ∀ n (h : G), (h : L ≃ₐ[F] L) (P.coeff n) = P.coeff n := by
      intro n h
      have : P.map ((h : L ≃ₐ[F] L) : L →+* L) = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
        simp only [Equiv.coe_mulLeft, RingHom.coe_coe, htg, map_mul, mul_assoc]
      simpa using congrArg (fun Q ↦ Q.coeff n) this
    have hlifts : P ∈ Polynomial.lifts (algebraMap F L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n ↦ (IsGalois.mem_range_algebraMap_iff_fixed (P.coeff n)).mpr fun h ↦ hfix n h
    obtain ⟨Q, hQ, hQdeg, hQmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hPmon
    have hQroot : Polynomial.aeval (t π) Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hQ, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
      simp
    have hdeg : ((Ψ π).map ψ).natDegree ≤ P.natDegree := by
      rw [hN, (minpoly.monic (hint π).tower_top).natDegree_map, ← hQdeg]
      exact natDegree_le_of_dvd (minpoly.dvd F (t π) hQroot) hQmon.ne_zero
    exact eq_of_monic_of_dvd_of_natDegree_le hPmon hNmon hdvd hdeg
  have hfibre : ∀ π π', Ψ π' = Ψ π ↔ ∃ g : G, π' = σ g * π := by
    intro π π'
    constructor
    · intro h
      have h0 : ((Ψ π).map ψ).eval (t π') = 0 := by
        rw [← h, eval_map, ← aeval_def]; exact minpoly.aeval _ _
      rw [hΨL, eval_prod] at h0
      obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨g, htinj (sub_eq_zero.mp (by simpa using hg))⟩
    · rintro ⟨g, rfl⟩
      simp only [Ψ, ← htg]
      exact minpoly.algEquiv_eq ((g : L ≃ₐ[F] L).restrictScalars K[X]) (t π)
  have hfibre_eq : ∀ π, (Finset.univ.filter fun π' ↦ Ψ π' = Ψ π) =
      Finset.univ.image fun g : G ↦ σ g * π := by
    intro π
    ext π'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hfibre π π']
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  have hσπinj : ∀ π, Function.Injective fun g : G ↦ σ g * π := fun π g g' h ↦
    hσinj (mul_right_cancel h)
  have hfibre_card : ∀ π, (Finset.univ.filter fun π' ↦ Ψ π' = Ψ π).card = Fintype.card G := by
    intro π
    rw [hfibre_eq, Finset.card_image_of_injective _ (hσπinj π), Finset.card_univ]
  set 𝒪 := Finset.univ.image Ψ with h𝒪
  have hrep : ∀ Ψ₀ ∈ 𝒪, ∃ π, Ψ π = Ψ₀ := fun Ψ₀ h ↦ by
    obtain ⟨π, -, hπ⟩ := Finset.mem_image.mp h; exact ⟨π, hπ⟩
  have hconst : ∀ F : K[X][X] → ℕ, (∀ π, F (Ψ π) = Fintype.card G) →
      ∑ Ψ₀ ∈ 𝒪, F Ψ₀ = m ! := fun F hF ↦ by
    have := Finset.card_eq_sum_card_fiberwise (f := Ψ) (s := Finset.univ) (t := 𝒪)
      (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    rw [this]
    refine Finset.sum_congr rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hF, hfibre_card]
  have hprod : ∏ Ψ₀ ∈ 𝒪, Ψ₀ = galoisResolvent f c' := by
    apply Polynomial.map_injective ψ hψ
    rw [Polynomial.map_prod, hΦ, ← Finset.prod_fiberwise_of_maps_to (g := Ψ) (t := 𝒪)
      (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))]
    refine Finset.prod_congr rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hΨL, hfibre_eq, Finset.prod_image fun g _ g' _ hg ↦ hσπinj π hg]
  have hcomp : ψ.comp (frX : K[X] →+* K[X]) = σt.comp ψ := RingHom.ext fun x ↦ (hσtψ x).symm
  have hTC : ∀ π₀ τ, Polynomial.aeval (t π₀) (twistedComp (fr : K →+* K) (Ψ π₀)
      (resolventPerm f c' τ) (resolventDisc f c')) =
      ψ (resolventDisc f c') ^ (Ψ π₀).natDegree *
        (((Ψ π₀).map ψ).map σt).eval (t (π₀ * τ)) := by
    intro π₀ τ
    have hR : Polynomial.aeval (t π₀) (resolventPerm f c' τ) =
        ψ (resolventDisc f c') * t (π₀ * τ) := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (galoisResolvent_spec f c' ψ b hb).2.2 τ π₀
    have hmap : ((Ψ π₀).map ψ).map σt = ((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ := by
      rw [Polynomial.map_map, Polynomial.map_map, hcomp]
    have hdeg : (((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ).natDegree < (Ψ π₀).natDegree + 1 :=
      Nat.lt_succ_of_le (natDegree_map_le.trans natDegree_map_le)
    rw [hmap, eval_eq_sum_range' hdeg, twistedComp]
    simp only [map_sum, map_mul, aeval_C, map_pow, hR]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ (Ψ π₀).natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_map, coeff_map]
    have : ((Ψ π₀).coeff k).map (fr : K →+* K) = frX ((Ψ π₀).coeff k) := rfl
    rw [show algebraMap K[X] L = ψ from rfl, this, mul_pow,
      show ψ (resolventDisc f c') ^ (Ψ π₀).natDegree =
          ψ (resolventDisc f c') ^ ((Ψ π₀).natDegree - k) * ψ (resolventDisc f c') ^ k by
        rw [← pow_add, Nat.sub_add_cancel hk']]
    simp only [RingEquiv.coe_toRingHom]
    ring
  have hT : ∀ π₀, (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
      Ψ π₀ ∣ twistedComp (fr : K →+* K) (Ψ π₀) (resolventPerm f c' τ) (resolventDisc f c')) =
      Finset.univ.image fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← minpoly.isIntegrallyClosed_dvd_iff (hint π₀), hTC]
    refine Iff.trans (mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hΔψ))) ?_
    rw [hΨL, Polynomial.map_prod, eval_prod]
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, hσtt]
    rw [Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      rw [← htinj hg]; group
    · rintro ⟨g, rfl⟩
      refine ⟨g, congrArg t ?_⟩
      group
  have hTinj : ∀ π₀, Function.Injective fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀ g g' h
    simp only [mul_left_cancel_iff, mul_right_cancel_iff] at h
    exact hσinj h
  refine ⟨𝒪, fun Ψ₀ h ↦ ?_, hprod, ?_, ?_⟩
  · obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    exact ⟨hΨmon π, hΨirr π⟩
  · refine hconst _ fun π ↦ ?_
    rw [hT, Finset.card_image_of_injective _ (hTinj π), Finset.card_univ]
  · refine hconst _ fun π ↦ ?_
    rw [hT, Finset.sum_image fun g _ g' _ hg ↦ hTinj π hg, ← sum_card_fixed_mul hm0 σ htrans πσ]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simpa only [mul_assoc] using card_fixed_conj (πσ * σ g) π
end Polynomial
end CurveSource05
section CurveSource06
open Polynomial Finset
open scoped Polynomial.Bivariate
theorem FiniteField.exists_algebraMap_eq_of_pow_card_eq {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {x : L} (hx : x ^ Fintype.card F = x) :
    ∃ a : F, algebraMap F L a = x := by
  classical
  by_contra hne
  push Not at hne
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set p : L[X] := X ^ q - X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  set S := Finset.univ.image (algebraMap F L)
  have hS : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ]
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h; exact hne a ha), hS] at hcard
  have := (Multiset.toFinset_card_le _).trans (card_roots' p)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow] at this
  omega
namespace Polynomial.Bivariate
variable {R : Type*} [CommRing R]
theorem totalDegree_equivMvPolynomial_le_of_weightedDegreeLE {g : R[X][Y]} {T : ℕ}
    (hg : WeightedDegreeLE 1 T g) : (equivMvPolynomial R g).totalDegree ≤ T := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hs' : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  have hcoeff := MvPolynomial.mem_support_iff.mp hs
  rw [hs', coeff_equivMvPolynomial] at hcoeff
  have hj : g.coeff (s 1) ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  have hi : s 0 ≤ (g.coeff (s 1)).natDegree := le_natDegree_of_ne_zero hcoeff
  have := hg (s 1) hj
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  omega
theorem weightedDegreeLE_one_totalDegree (g : R[X][Y]) :
    WeightedDegreeLE 1 (equivMvPolynomial R g).totalDegree g := fun j hj => by
  simpa using natDegree_coeff_add_le_totalDegree g j hj
theorem WeightedDegreeLE.of_dvd {K : Type*} [Field K] {Ψ Φ : K[X][X]} (hΦ : Φ ≠ 0) (h : Ψ ∣ Φ)
    {T : ℕ} (hT : WeightedDegreeLE 1 T Φ) : WeightedDegreeLE 1 T Ψ := by
  obtain ⟨Q, rfl⟩ := h
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hΦ
  have hΨ : Ψ ≠ 0 := left_ne_zero_of_mul hΦ
  have htot := totalDegree_equivMvPolynomial_le_of_weightedDegreeLE hT
  have hne : ∀ g : K[X][X], g ≠ 0 → equivMvPolynomial K g ≠ 0 := fun g hg => by
    rwa [ne_eq, map_eq_zero_iff _ (equivMvPolynomial K).injective]
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain (hne _ hΨ) (hne _ hQ)] at htot
  exact (weightedDegreeLE_one_totalDegree Ψ).mono (by omega)
end Polynomial.Bivariate
namespace Polynomial.Bivariate
theorem existsUnique_factor_root {K : Type*} [Field K] {𝒪 : Finset K[X][X]} {Φ : K[X][X]}
    (hΦ : ∏ Ψ ∈ 𝒪, Ψ = Φ) {a : K} {ι : Type*} [Fintype ι] {t : ι → K}
    (ht : Function.Injective t) (hspl : Φ.map (evalRingHom a) = ∏ i, (X - C (t i))) (i : ι) :
    (∃! Ψ, Ψ ∈ 𝒪 ∧ Ψ.evalEval a (t i) = 0) ∧
      ∀ Ψ ∈ 𝒪, Ψ.evalEval a (t i) = 0 → (derivative Ψ).evalEval a (t i) ≠ 0 := by
  classical
  set P : K[X][X] → K[X] := fun Ψ => Ψ.map (evalRingHom a)
  have hprod : ∏ Ψ ∈ 𝒪, P Ψ = ∏ j, (X - C (t j)) := by
    rw [← hspl, ← hΦ, Polynomial.map_prod]
  have hne : ∏ j, (X - C (t j)) ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
  have hPne : ∀ Ψ ∈ 𝒪, P Ψ ≠ 0 := fun Ψ hΨ h =>
    hne (hprod ▸ Finset.prod_eq_zero hΨ h)
  have hmult_prod : ∀ (s : Finset K[X][X]), s ⊆ 𝒪 →
      (∏ Ψ ∈ s, P Ψ).rootMultiplicity (t i) = ∑ Ψ ∈ s, (P Ψ).rootMultiplicity (t i) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert Ψ s hΨ ih =>
      have hs' : s ⊆ 𝒪 := (Finset.subset_insert _ _).trans hs
      rw [Finset.prod_insert hΨ, Finset.sum_insert hΨ, rootMultiplicity_mul, ih hs']
      exact mul_ne_zero (hPne Ψ (hs (Finset.mem_insert_self _ _)))
        (Finset.prod_ne_zero_iff.mpr fun Ψ' h => hPne Ψ' (hs' h))
  have hone : ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) = 1 := by
    rw [← hmult_prod 𝒪 subset_rfl, hprod, ← count_roots, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun j => X - C (t j)) =
        (Finset.univ.val.map t).map (fun x => X - C x) by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
    rw [Multiset.count_eq_one_of_mem (Multiset.Nodup.map ht Finset.univ.nodup)
      (Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  have hroot : ∀ Ψ, Ψ.evalEval a (t i) = 0 ↔ (P Ψ).IsRoot (t i) := fun Ψ => by
    rw [IsRoot, map_evalRingHom_eval]
  refine ⟨?_, fun Ψ hΨ h0 h1 => ?_⟩
  · obtain ⟨Ψ, hΨ, hpos⟩ : ∃ Ψ ∈ 𝒪, 0 < (P Ψ).rootMultiplicity (t i) := by
      by_contra! h
      rw [Finset.sum_eq_zero fun Ψ hΨ => Nat.le_zero.mp (h Ψ hΨ)] at hone
      exact zero_ne_one hone
    refine ⟨Ψ, ⟨hΨ, (hroot Ψ).mpr ((rootMultiplicity_pos (hPne Ψ hΨ)).mp hpos)⟩, ?_⟩
    rintro Ψ' ⟨hΨ', h'⟩
    by_contra hne'
    have h1 : 0 < (P Ψ').rootMultiplicity (t i) :=
      (rootMultiplicity_pos (hPne Ψ' hΨ')).mpr ((hroot Ψ').mp h')
    have : (P Ψ).rootMultiplicity (t i) + (P Ψ').rootMultiplicity (t i) ≤
        ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) := by
      rw [← Finset.sum_pair (f := fun Ψ => (P Ψ).rootMultiplicity (t i)) (Ne.symm hne')]
      exact Finset.sum_le_sum_of_subset (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hΨ
        · rw [Finset.mem_singleton.mp hx]; exact hΨ')
    omega
  · have hlt : 1 < (P Ψ).rootMultiplicity (t i) := by
      rw [one_lt_rootMultiplicity_iff_isRoot (hPne Ψ hΨ)]
      refine ⟨(hroot Ψ).mp h0, ?_⟩
      rw [IsRoot, show derivative (P Ψ) = (derivative Ψ).map (evalRingHom a) from
        derivative_map _ _, map_evalRingHom_eval]
      exact h1
    have := Finset.single_le_sum (f := fun Ψ => (P Ψ).rootMultiplicity (t i))
      (fun _ _ => Nat.zero_le _) hΨ
    omega
end Polynomial.Bivariate
namespace Polynomial
theorem evalEval_twistedComp {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X]) (Δ : K[X])
    {a u : K} (ha : fr a = a) (hR : R.evalEval a u = Δ.eval a * fr u) :
    (twistedComp fr Ψ R Δ).evalEval a u = Δ.eval a ^ Ψ.natDegree * fr (Ψ.evalEval a u) := by
  have hcoef : ∀ k, ((Ψ.coeff k).map fr).eval a = fr ((Ψ.coeff k).eval a) := fun k => by
    rw [eval_map, eval, hom_eval₂, RingHom.comp_id, ha]
  have hΨ : Ψ.evalEval a u = ∑ k ∈ range (Ψ.natDegree + 1), (Ψ.coeff k).eval a * u ^ k := by
    rw [← map_evalRingHom_eval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    simp [coeff_map]
  rw [twistedComp, evalEval_finsetSum, hΨ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  rw [evalEval_mul, evalEval_C, evalEval_pow, hR, eval_mul, eval_pow, hcoef, map_mul, map_pow,
    mul_pow, show Δ.eval a ^ Ψ.natDegree = Δ.eval a ^ (Ψ.natDegree - k) * Δ.eval a ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
  ring
end Polynomial
namespace Polynomial.Bivariate
theorem weightedDegreeLE_zero_twistedComp {K : Type*} [Field K] (fr : K →+* K) {Ψ R : K[X][X]}
    {Δ : K[X]} {DΨ DR DΔ : ℕ} (hΨ : WeightedDegreeLE 0 DΨ Ψ) (hR : WeightedDegreeLE 0 DR R)
    (hΔ : Δ.natDegree ≤ DΔ) :
    WeightedDegreeLE 0 (Ψ.natDegree * (DΔ + DR) + DΨ) (twistedComp fr Ψ R Δ) := by
  refine WeightedDegreeLE.sum _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  have hC : (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr).natDegree ≤
      (Ψ.natDegree - k) * DΔ + DΨ :=
    (natDegree_mul_le).trans (Nat.add_le_add
      ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hΔ))
      (natDegree_map_le.trans (hΨ.coeff_natDegree_le k)))
  refine ((WeightedDegreeLE.C hC).mul (hR.pow k)).mono ?_
  have : (Ψ.natDegree - k) * DΔ ≤ Ψ.natDegree * DΔ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have : k * DR ≤ Ψ.natDegree * DR := Nat.mul_le_mul_right _ hk'
  nlinarith
end Polynomial.Bivariate
namespace Polynomial
theorem natDegree_twistedComp_le {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X])
    (Δ : K[X]) : (twistedComp fr Ψ R Δ).natDegree ≤ Ψ.natDegree * R.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  exact Nat.mul_le_mul_right _ hk'
end Polynomial
end CurveSource06
section CurveSource07
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial.Bivariate
section CommRing
variable {R : Type*} [CommRing R]
noncomputable def derivX (g : R[X][Y]) : R[X][Y] :=
  ∑ j ∈ g.support, monomial j (derivative (g.coeff j))
@[simp]
theorem coeff_derivX (g : R[X][Y]) (j : ℕ) : (derivX g).coeff j = derivative (g.coeff j) := by
  rw [derivX, finset_sum_coeff]
  simp only [coeff_monomial]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun h => absurd hj h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b hb => if_neg fun h => hj (by rw [← h]; exact hb)]
    rw [notMem_support_iff.mp hj, derivative_zero]
theorem derivX_add (g h : R[X][Y]) : derivX (g + h) = derivX g + derivX h := by
  ext1 j; simp
theorem derivX_smul (c : R) (g : R[X][Y]) : derivX (c • g) = c • derivX g := by
  ext1 j; simp
theorem derivX_mul (g h : R[X][Y]) : derivX (g * h) = derivX g * h + g * derivX h := by
  ext1 j
  simp only [coeff_derivX, coeff_mul, coeff_add, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]
@[simp]
theorem derivX_C (a : R[X]) : derivX (C a : R[X][Y]) = C (derivative a) := by
  ext1 j; simp [coeff_C]; split_ifs <;> simp
@[simp]
theorem derivX_X : derivX (X : R[X][Y]) = 0 := by
  ext1 j; simp [coeff_X]; split_ifs <;> simp
noncomputable def derivXLinear : R[X][Y] →ₗ[R] R[X][Y] where
  toFun := derivX
  map_add' := derivX_add
  map_smul' := derivX_smul
noncomputable def curveDeriv (Ψ : R[X][Y]) : R[X][Y] →ₗ[R] R[X][Y] :=
  LinearMap.mulLeft R (derivative Ψ) ∘ₗ derivXLinear -
    LinearMap.mulLeft R (derivX Ψ) ∘ₗ (derivative : R[X][Y] →ₗ[R[X]] R[X][Y]).restrictScalars R
theorem curveDeriv_apply (Ψ g : R[X][Y]) :
    curveDeriv Ψ g = derivative Ψ * derivX g - derivX Ψ * derivative g := rfl
namespace WeightedDegreeLE
variable {w n : ℕ} {g : R[X][Y]}
theorem derivX (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivX g) := by
  intro j hj
  rw [coeff_derivX] at hj ⊢
  have hgj : g.coeff j ≠ 0 := fun h => by simp [h] at hj
  exact (Nat.add_le_add_right (natDegree_derivative_le _) _).trans
    ((Nat.add_le_add_right (Nat.sub_le _ 1) _).trans (hg j hgj))
theorem curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w (n + nΨ) (curveDeriv Ψ g) := by
  rw [curveDeriv_apply, add_comm n]
  exact (hΨ.derivative.mul hg.derivX).sub (hΨ.derivX.mul hg.derivative)
theorem iterate_curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) (j : ℕ) :
    WeightedDegreeLE w (n + j * nΨ) ((Polynomial.Bivariate.curveDeriv Ψ)^[j] g) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    exact WeightedDegreeLE.curveDeriv hΨ ih
end WeightedDegreeLE
end CommRing
section Branch
variable {K : Type*} [Field K]
noncomputable def branchEval (a : K) (β : PowerSeries K) : K[X][Y] →+* PowerSeries K :=
  (eval₂RingHom (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom β)
theorem branchEval_apply (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    branchEval a β g =
      (g.map (aeval (R := K)
        (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β := by
  rw [branchEval, coe_eval₂RingHom, eval_map]
theorem branchEval_smul (a : K) (β : PowerSeries K) (c : K) (g : K[X][Y]) :
    branchEval a β (c • g) = c • branchEval a β g := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  simp [branchEval, Polynomial.algebraMap_apply]
theorem derivative_branchEval (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    PowerSeries.derivative K (branchEval a β g) =
      branchEval a β (derivX g) + branchEval a β (derivative g) * PowerSeries.derivative K β := by
  induction g using Polynomial.induction_on with
  | C h =>
    simp [branchEval]
  | add g h hg hh =>
    rw [map_add, map_add, hg, hh, derivX_add, derivative_add, map_add, map_add]
    ring
  | monomial n h ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      derivX_mul (C h * X ^ n), derivative_mul (f := C h * X ^ n)]
    simp [branchEval]
    ring
theorem branchEval_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) :
    branchEval a β (curveDeriv Ψ g) =
      branchEval a β (derivative Ψ) * PowerSeries.derivative K (branchEval a β g) := by
  have h0 := derivative_branchEval a β Ψ
  rw [hβ, map_zero] at h0
  rw [curveDeriv_apply, map_sub, map_mul, map_mul, derivative_branchEval,
    eq_neg_of_add_eq_zero_left h0.symm]
  ring
theorem branchEval_iterate_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) (j : ℕ) :
    branchEval a β ((curveDeriv Ψ)^[j] g) =
      (fun G => branchEval a β (derivative Ψ) * PowerSeries.derivative K G)^[j]
        (branchEval a β g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', branchEval_curveDeriv hβ, ih]
end Branch
end Polynomial.Bivariate
end CurveSource07
section CurveSource08
open Polynomial
namespace Polynomial
variable {K : Type*} [Field K]
private theorem constantCoeff_comp_aeval_C_add_X (a : K) :
    PowerSeries.constantCoeff.comp
      (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom =
      evalRingHom a := by
  ext <;> simp
theorem constantCoeff_eval_map_aeval_C_add_X (Ψ : K[X][X]) (a : K) (β : PowerSeries K) :
    PowerSeries.constantCoeff
        ((Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β) =
      Ψ.evalEval a (PowerSeries.constantCoeff β) := by
  rw [eval_map, hom_eval₂, constantCoeff_comp_aeval_C_add_X, eval₂_evalRingHom]
theorem exists_powerSeries_root_of_simple_root {Ψ : K[X][X]} (hΨ : Ψ.Monic) {a b : K}
    (h0 : Ψ.evalEval a b = 0) (h1 : (derivative Ψ).evalEval a b ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧
      (Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β = 0 := by
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  have hmon : (Ψ.map φ).Monic := hΨ.map φ
  have hc : ∀ f : K[X][X], PowerSeries.constantCoeff ((f.map φ).eval (PowerSeries.C b)) =
      f.evalEval a b := fun f => by
    rw [constantCoeff_eval_map_aeval_C_add_X]; simp
  have hmem : (Ψ.map φ).eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hc, h0]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((Ψ.map φ).derivative.eval (PowerSeries.C b))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, hc]
    exact h1.isUnit
  obtain ⟨β, hβ, hβb⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Ψ.map φ) hmon (PowerSeries.C b) hmem hunit
  refine ⟨β, ?_, hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hβb
end Polynomial
namespace Polynomial
variable {K : Type*} [Field K]
theorem order_aeval_C_add_X {r : K[X]} (hr : r ≠ 0) (a : K) :
    (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K) r).order =
      r.rootMultiplicity a := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hq0 : q.eval a ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, PowerSeries.order_mul, map_sub, aeval_X, aeval_C,
    show (PowerSeries.C a + PowerSeries.X : PowerSeries K) -
      algebraMap K (PowerSeries K) a = PowerSeries.X by simp,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_unit, add_zero]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K) q) = q.eval a :=
    RingHom.congr_fun (constantCoeff_comp_aeval_C_add_X a) q
  rw [h]; exact hq0.isUnit
theorem sum_rootMultiplicity_le_natDegree {p : K[X]} (hp : p ≠ 0) (A : Finset K) :
    ∑ a ∈ A, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ A, p.rootMultiplicity a = ∑ a ∈ A, p.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ A ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
        exact Multiset.count_eq_zero.mpr (by simpa using ha)
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p
end Polynomial
namespace Polynomial
variable {K : Type*} [Field K]
theorem sum_order_le_rootMultiplicity_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (hres : resultant Ψ g ≠ 0) (a : K) (T : Finset (PowerSeries K))
    (hT : ∀ t ∈ T,
      (Ψ.map (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t
        = 0) :
    ∑ t ∈ T, ((g.map (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order ≤
        ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
  classical
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  set Ψa := Ψ.map φ
  set ga := g.map φ
  have hΨa : Ψa.Monic := hΨ.map φ
  have hΨa0 : Ψa ≠ 0 := hΨa.ne_zero
  have hle : T.val ≤ Ψa.roots :=
    (Multiset.le_iff_subset T.nodup).mpr fun t ht =>
      (mem_roots hΨa0).mpr (hT t (Finset.mem_def.mpr ht))
  obtain ⟨H, hH⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hΨa0 T.val).mpr hle
  set Pr : (PowerSeries K)[X] := ∏ t ∈ T, (X - C t)
  have hPr : (T.val.map fun t => X - C t).prod = Pr := rfl
  rw [hPr] at hH
  have hPrm : Pr.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hHm : H.Monic := hPrm.of_mul_monic_left (hH ▸ hΨa)
  have hdeg : Ψ.natDegree = Pr.natDegree + H.natDegree := by
    rw [← hΨ.natDegree_map φ, ← hPrm.natDegree_mul hHm, ← hH]
  have hga : ga.natDegree ≤ g.natDegree := natDegree_map_le
  have hφres : φ (resultant Ψ g) =
      (∏ t ∈ T, ga.eval t) * resultant H ga H.natDegree g.natDegree := by
    rw [resultant, ← resultant, ← resultant_map_map, hdeg]
    show Ψa.resultant ga _ _ = _
    rw [hH, resultant_mul_left _ _ _ _ hga,
      resultant_prod_left _ _ _ _ (by simp [leadingCoeff_X_sub_C]) hga]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [natDegree_X_sub_C, ← pow_one (X - C t), resultant_X_sub_C_pow_left _ _ _ _ hga, pow_one]
  have hord := order_aeval_C_add_X hres a
  rw [← hord]
  show _ ≤ (φ (resultant Ψ g)).order
  rw [hφres, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add
theorem sum_order_le_natDegree_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (S : Finset (K × K)) (β : K × K → PowerSeries K)
    (hβ : ∀ P ∈ S, PowerSeries.constantCoeff (β P) = P.2 ∧
      (Ψ.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P) = 0)
    (hres : resultant Ψ g ≠ 0) :
    ∑ P ∈ S, ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
      (β P)).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  classical
  set A := S.image Prod.fst
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := A)
    (fun P hP => Finset.mem_image_of_mem _ hP)]
  calc ∑ a ∈ A, ∑ P ∈ S with P.1 = a,
        ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
          (β P)).order
      ≤ ∑ a ∈ A, ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hinj : Set.InjOn β (S.filter fun P => P.1 = a) := by
          intro P hP P' hP' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hP hP'
          have h2 : P.2 = P'.2 := by rw [← (hβ P hP.1).1, ← (hβ P' hP'.1).1, h]
          exact Prod.ext (hP.2.trans hP'.2.symm) h2
        rw [Finset.sum_congr rfl (g := fun P => ((g.map (aeval (R := K)
          (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P)).order)
          (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          ← Finset.sum_image (f := fun t => ((g.map (aeval (R := K)
            (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order) hinj]
        refine sum_order_le_rootMultiplicity_resultant hΨ hres a _ fun t ht => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hPS, rfl⟩ := Finset.mem_filter.mp hP
        exact (hβ P hPS).2
    _ = ((∑ a ∈ A, (resultant Ψ g).rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
        exact_mod_cast sum_rootMultiplicity_le_natDegree hres A
end Polynomial
end CurveSource08
section CurveSource09
open Polynomial
namespace Polynomial
theorem natDegree_det_le_of_natDegree_le_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R[X]) (a b : ι → ℤ)
    (hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) ≤ a i + b j) :
    M.det.natDegree ≤ (∑ i, a i + ∑ j, b j).toNat := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h, natDegree_zero]
    exact Nat.zero_le _
  push Not at h0
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ((∑ i, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ ∑ i, a i + ∑ j, b j := by
    push_cast
    calc ∑ i, ((M (σ i) i).natDegree : ℤ) ≤ ∑ i, (a (σ i) + b i) :=
          Finset.sum_le_sum fun i _ => hM _ _ (h0 i)
      _ = ∑ i, a i + ∑ j, b j := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  omega
end Polynomial
namespace Polynomial
theorem natDegree_resultant_le_of_weightedDegree_le {R : Type*} [CommRing R] {Ψ g : R[X][X]}
    (hΨ : Ψ.Monic) {w n : ℕ}
    (hΨw : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree)
    (hgw : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n) :
    (resultant Ψ g).natDegree ≤ Ψ.natDegree * n := by
  classical
  set m := Ψ.natDegree
  set k := g.natDegree
  let a : Fin (m + k) → ℤ := fun i => -((w : ℤ) * (i : ℕ))
  let b : Fin (m + k) → ℤ := fun j => j.addCases (fun j₁ => (n : ℤ) + w * (j₁ : ℕ))
    (fun j₁ => (w : ℤ) * m + w * (j₁ : ℕ))
  have hbound := natDegree_det_le_of_natDegree_le_add (sylvester Ψ g m k) a b ?_
  · refine hbound.trans (le_of_eq ?_)
    have hsum : ∑ i, a i + ∑ j, b j = ((m * n : ℕ) : ℤ) := by
      simp [a, b, Fin.sum_univ_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]; exact Int.toNat_natCast _
  · have key : ∀ (p : R[X][X]) (c d : ℕ), (∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + w * j ≤ c) →
        ∀ i j : ℕ, (if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0) ≠ 0 →
          ((if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0).natDegree : ℤ) ≤
            -(w * i) + (c + w * j) := by
      intro p c d hp i j hij
      split_ifs at hij ⊢ with hi
      · have h' := hp _ hij
        zify [hi.1] at h'
        linarith
      · exact absurd rfl hij
    intro i j hij
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, b, a] at hij ⊢
      exact key g n k hgw _ _ hij
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, b, a] at hij ⊢
      exact key Ψ (w * m) m hΨw _ _ hij
end Polynomial
end CurveSource09
section CurveSource10
namespace PowerSeries
variable {K : Type*} [Field K]
theorem order_mul_derivative_eq {u F : K⟦X⟧} (hu : constantCoeff u ≠ 0) {t : ℕ}
    (hF : F.order = (t + 1 : ℕ)) (ht : ((t + 1 : ℕ) : K) ≠ 0) :
    (u * d⁄dX K F).order = t := by
  have hu0 : u.order = 0 := by
    by_contra h
    exact hu (order_ne_zero_iff_constCoeff_eq_zero.mp h)
  rw [order_mul, hu0, zero_add, order_eq_nat]
  obtain ⟨h1, h2⟩ := order_eq_nat.mp hF
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    exact mul_ne_zero h1 (by exact_mod_cast ht)
  · rw [coeff_derivative, h2 (i + 1) (by omega), zero_mul]
theorem nat_le_order_of_constantCoeff_iterate_eq_zero {u : K⟦X⟧} (hu : constantCoeff u ≠ 0)
    (F : K⟦X⟧) {k : ℕ} (hk : ∀ t : ℕ, 0 < t → t < k → (t : K) ≠ 0)
    (h : ∀ j < k, constantCoeff ((fun G => u * d⁄dX K G)^[j] F) = 0) :
    (k : ℕ∞) ≤ F.order := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, F.order = r := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt) |>.imp
    fun _ h => h.symm
  have hrk : r < k := by exact_mod_cast hr ▸ hlt
  have key : ∀ i ≤ r, ((fun G => u * d⁄dX K G)^[i] F).order = (r - i : ℕ) := by
    intro i hi
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h' := ih (by omega)
      rw [show r - i = (r - (i + 1)) + 1 by omega] at h'
      exact order_mul_derivative_eq hu h' (hk _ (by omega) (by omega))
  have h0 := key r le_rfl
  rw [Nat.sub_self, Nat.cast_zero] at h0
  exact (order_ne_zero_iff_constCoeff_eq_zero.mpr (h r hrk)) h0
end PowerSeries
end CurveSource10
section CurveSource11
namespace PowerSeries
variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
private lemma eq_of_add_mul_eq {σ o₁ o₂ t₁ t₂ : ℕ} (h₁ : o₁ < σ) (h₂ : o₂ < σ)
    (h : o₁ + σ * t₁ = o₂ + σ * t₂) : o₁ = o₂ := by
  have := congrArg (· % σ) h
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using this
private lemma aux (a : ℕ) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧} (hy : LinearIndependent K y) :
    ∀ (n : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U], Module.finrank K U = n →
      (∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) →
      ∀ u : ι → K⟦X⟧, (∀ i, u i ∈ U) →
        ((∑ i, u i * y i ^ p ^ a = 0) → ∀ i, u i = 0) ∧
        (∑ i, u i * y i ^ p ^ a ≠ 0 → ∃ v ∈ U, v ≠ 0 ∧
          ∃ N : ℕ, (∑ i, u i * y i ^ p ^ a).order = (v.order.toNat + p ^ a * N : ℕ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U _ hn hU u hu
  set σ := p ^ a
  by_cases hbot : U = ⊥
  · have h0 : ∀ i, u i = 0 := fun i => by simpa [hbot] using hu i
    simp [h0]
  have hex : ∃ o : ℕ, ∃ u ∈ U, u ≠ 0 ∧ u.order = o := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v.order.toNat, v, hv, hv0, (ENat.coe_toNat (order_eq_top.not.mpr hv0)).symm⟩
  classical
  set o₀ := Nat.find hex
  obtain ⟨e, he, he0, heo⟩ := Nat.find_spec hex
  have hmin : ∀ v ∈ U, v ≠ 0 → (o₀ : ℕ∞) ≤ v.order := by
    intro v hv hv0
    have hfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
    rw [← ENat.coe_toNat hfin]
    exact_mod_cast Nat.find_min' hex ⟨v, hv, hv0, (ENat.coe_toNat hfin).symm⟩
  have hγ : coeff o₀ e ≠ 0 := by
    have := coeff_order he0
    rwa [heo, ENat.toNat_coe] at this
  set U' : Submodule K K⟦X⟧ := U ⊓ LinearMap.ker (coeff o₀)
  have hU'le : U' ≤ U := inf_le_left
  have hU'lt : U' < U := lt_of_le_of_ne hU'le fun h => by
    have : e ∈ U' := h ▸ he
    exact hγ (LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2)
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hU'le
  have hrank : Module.finrank K U' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hU'lt
  have hU' : ∀ v ∈ U', v ≠ 0 → v.order < (σ : ℕ) := fun v hv hv0 => hU v (hU'le hv) hv0
  have hU'o : ∀ v ∈ U', v ≠ 0 → (o₀ : ℕ∞) < v.order := by
    intro v hv hv0
    refine lt_of_le_of_ne (hmin v (hU'le hv) hv0) fun h => ?_
    have hc := coeff_order hv0
    rw [← h, ENat.toNat_coe] at hc
    exact hc (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2)
  set c : ι → K := fun i => coeff o₀ (u i) / coeff o₀ e
  set u' : ι → K⟦X⟧ := fun i => u i - c i • e
  have hu' : ∀ i, u' i ∈ U' := by
    intro i
    refine Submodule.mem_inf.mpr ⟨U.sub_mem (hu i) (U.smul_mem _ he), ?_⟩
    simp [u', c, LinearMap.mem_ker, div_mul_cancel₀ _ hγ]
  obtain ⟨ih1, ih2⟩ := ih _ hrank U' rfl hU' u' hu'
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  set fr := iterateFrobeniusEquiv K p a
  set z : K⟦X⟧ := ∑ i, fr.symm (c i) • y i
  have hzpow : z ^ σ = ∑ i, c i • y i ^ σ := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
    congr 1
    have := fr.apply_symm_apply (c i)
    rwa [iterateFrobeniusEquiv_def] at this
  have hsplit : ∑ i, u i * y i ^ σ = e * z ^ σ + ∑ i, u' i * y i ^ σ := by
    rw [hzpow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  by_cases hz : z = 0
  ·
    have hc0 : ∀ i, c i = 0 := by
      intro i
      have := (Fintype.linearIndependent_iff.mp hy) (fun i => fr.symm (c i)) hz i
      simpa using this
    have huu : ∀ i, u' i = u i := fun i => by simp [u', hc0 i]
    simp only [huu] at ih1 ih2
    refine ⟨ih1, fun hne => ?_⟩
    obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hne
    exact ⟨v, hU'le hv, hv0, N, hN⟩
  ·
    have hzfin : z.order ≠ ⊤ := order_eq_top.not.mpr hz
    set t := z.order.toNat
    have hA : (e * z ^ σ).order = (o₀ + σ * t : ℕ) := by
      rw [order_mul, order_pow, heo, ← ENat.coe_toNat hzfin, nsmul_eq_mul]
      push_cast; ring
    have key : ∃ v ∈ U, v ≠ 0 ∧ ∃ N : ℕ,
        (∑ i, u i * y i ^ σ).order = (v.order.toNat + σ * N : ℕ) := by
      rw [hsplit]
      have heord : e.order.toNat = o₀ := by rw [heo, ENat.toNat_coe]
      by_cases hB : ∑ i, u' i * y i ^ σ = 0
      · exact ⟨e, he, he0, t, by rw [hB, add_zero, hA, heord]⟩
      · obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hB
        have hvfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
        have hvlt : v.order.toNat < σ := by
          have := hU' v hv hv0
          rw [← ENat.coe_toNat hvfin] at this
          exact_mod_cast this
        have hvgt : o₀ < v.order.toNat := by
          have := hU'o v hv hv0
          rw [← ENat.coe_toNat hvfin] at this
          exact_mod_cast this
        have ho₀σ : o₀ < σ := hvgt.trans hvlt
        have hne : (e * z ^ σ).order ≠ (∑ i, u' i * y i ^ σ).order := by
          rw [hA, hN]
          intro h
          have := eq_of_add_mul_eq ho₀σ hvlt (by exact_mod_cast h)
          omega
        rw [order_add_of_order_ne _ _ hne]
        rcases le_total (e * z ^ σ).order (∑ i, u' i * y i ^ σ).order with hle | hle
        · exact ⟨e, he, he0, t, by rw [min_eq_left hle, hA, heord]⟩
        · exact ⟨v, hU'le hv, hv0, N, by rw [min_eq_right hle, hN]⟩
    refine ⟨fun h0 => ?_, fun _ => key⟩
    obtain ⟨v, -, -, N, hN⟩ := key
    rw [h0, order_zero] at hN
    exact absurd hN (ENat.top_ne_coe _)
theorem eq_zero_of_sum_mul_pow_eq_zero (a : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U]
    (hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧}
    (hy : LinearIndependent K y) {u : ι → K⟦X⟧} (hu : ∀ i, u i ∈ U)
    (h : ∑ i, u i * y i ^ p ^ a = 0) (i : ι) : u i = 0 :=
  (aux p a hy _ U rfl hU u hu).1 h i
end PowerSeries
end CurveSource11
section CurveSource12
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem constantCoeff_branchEval {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (g : K[X][Y]) :
    PowerSeries.constantCoeff (branchEval a β g) = g.evalEval a b := by
  rw [branchEval_apply, constantCoeff_eval_map_aeval_C_add_X, hβ0]
noncomputable def twistedDerivative (u : PowerSeries K) : PowerSeries K →ₗ[K] PowerSeries K :=
  LinearMap.mulLeft K u ∘ₗ (PowerSeries.derivative K).toLinearMap
theorem iterate_twistedDerivative (u : PowerSeries K) (j : ℕ) (G : PowerSeries K) :
    (fun G => u * PowerSeries.derivative K G)^[j] G = (twistedDerivative u ^ j) G := by
  rw [Module.End.pow_apply]; rfl
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
private theorem pow_iterateFrobeniusEquiv_symm (e : ℕ) (x : K) :
    ((iterateFrobeniusEquiv K p e).symm x) ^ p ^ e = x := by
  have := (iterateFrobeniusEquiv K p e).apply_symm_apply x
  rwa [iterateFrobeniusEquiv_def] at this
theorem le_order_branchEval_sum_mul_pow {Ψ : K[X][Y]} {a₀ b₀ : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b₀) (hβ : branchEval a₀ β Ψ = 0)
    (hP : (derivative Ψ).evalEval a₀ b₀ ≠ 0) {ι : Type*} [Fintype ι] (v W F : ι → K[X][Y])
    {a b k : ℕ} (hk : k ≤ p) (hkq : k * p ^ a ≤ p ^ (a + b)) {lam : K} (hlam : lam ≠ 0)
    (hF : ∀ i, (F i).evalEval a₀ b₀ = lam * (W i).evalEval a₀ b₀ ^ p ^ (a + b))
    (hE : ∀ j < k, (∑ i, ((curveDeriv Ψ)^[j] (v i)) ^ p ^ a * F i).evalEval a₀ b₀ = 0) :
    (k : ℕ∞) ≤ (branchEval a₀ β (∑ i, v i * W i ^ p ^ b)).order := by
  classical
  have : CharP (PowerSeries K) p :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p
  set ι₀ := branchEval a₀ β
  set ρ := p ^ a
  set q := p ^ (a + b)
  have hρ0 : 0 < ρ := pow_pos (Fact.out : p.Prime).pos a
  have hq : q = p ^ b * ρ := by simp only [q, ρ, pow_add, mul_comm]
  have hconst : ∀ g, PowerSeries.constantCoeff (ι₀ g) = g.evalEval a₀ b₀ :=
    constantCoeff_branchEval hβ0
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ ρ = x := pow_iterateFrobeniusEquiv_symm p a
  set c : ι → K := fun i => (W i).evalEval a₀ b₀ ^ q
  set γ : ι → K := fun i => fr.symm (c i)
  set G : PowerSeries K := ∑ i, γ i • ι₀ (v i)
  have h1 : (ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ = ∑ i, ι₀ (v i) ^ ρ * ι₀ (W i) ^ q := by
    rw [← map_pow, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, map_mul, map_pow, map_pow, hq, mul_comm (p ^ b)]
  have h3 : G ^ ρ = ∑ i, ι₀ (v i) ^ ρ * PowerSeries.C (c i) := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow, hfr, mul_comm]
  have hdiff : (q : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ).order := by
    rw [h1, h3, ← Finset.sum_sub_distrib]
    refine PowerSeries.nat_le_order _ _ fun d hd => ?_
    have hdvd : (PowerSeries.X : PowerSeries K) ^ q ∣
        ∑ i, (ι₀ (v i) ^ ρ * ι₀ (W i) ^ q - ι₀ (v i) ^ ρ * PowerSeries.C (c i)) := by
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      refine Dvd.dvd.mul_left ?_ _
      have hX : (PowerSeries.X : PowerSeries K) ∣ ι₀ (W i) - PowerSeries.C ((W i).evalEval a₀ b₀) :=
        PowerSeries.X_dvd_iff.mpr (by simp [hconst])
      rw [show PowerSeries.C (c i) = (PowerSeries.C ((W i).evalEval a₀ b₀)) ^ q by
        simp [c, map_pow], ← sub_pow_char_pow]
      exact pow_dvd_pow_of_dvd hX q
    exact PowerSeries.X_pow_dvd_iff.mp hdvd d hd
  have hG : (k : ℕ∞) ≤ G.order := by
    refine PowerSeries.nat_le_order_of_constantCoeff_iterate_eq_zero
      (u := ι₀ (derivative Ψ)) (by rw [hconst]; exact hP) G (fun t ht htk => ?_) fun j hj => ?_
    · intro h0
      rw [CharP.cast_eq_zero_iff K p] at h0
      exact absurd (Nat.le_of_dvd ht h0) (by omega)
    · have hit : (fun G => ι₀ (derivative Ψ) * PowerSeries.derivative K G)^[j] G =
          ∑ i, γ i • ι₀ ((curveDeriv Ψ)^[j] (v i)) := by
        rw [iterate_twistedDerivative, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← iterate_twistedDerivative, ← branchEval_iterate_curveDeriv hβ]
      rw [hit, map_sum]
      simp only [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, hconst]
      set s := ∑ i, γ i * ((curveDeriv Ψ)^[j] (v i)).evalEval a₀ b₀
      have hs : lam * s ^ ρ = 0 := by
        rw [sum_pow_char_pow, Finset.mul_sum]
        have := hE j hj
        simp only [evalEval_finsetSum, evalEval_mul, evalEval_pow, hF] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hfr]
        ring
      exact pow_eq_zero_iff (n := ρ) hρ0.ne' |>.mp
        ((mul_eq_zero.mp hs).resolve_left hlam)
  have hGρ : ((k * ρ : ℕ) : ℕ∞) ≤ (G ^ ρ).order := by
    rw [PowerSeries.order_pow, nsmul_eq_mul, mul_comm]
    push_cast
    exact mul_le_mul_right hG _
  have hsum : ((k * ρ : ℕ) : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ).order := by
    have := PowerSeries.min_order_le_order_add (G ^ ρ)
      ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ)
    rw [add_sub_cancel] at this
    refine le_trans (le_min hGρ (le_trans (by exact_mod_cast hkq) hdiff)) this
  rw [PowerSeries.order_pow, nsmul_eq_mul] at hsum
  generalize (ι₀ (∑ i, v i * W i ^ p ^ b)).order = o at hsum ⊢
  cases o with
  | top => exact le_top
  | coe n =>
    have : k * ρ ≤ ρ * n := by exact_mod_cast hsum
    exact_mod_cast Nat.le_of_mul_le_mul_left (by linarith) hρ0
section Auxiliary
theorem degree_lt_and_weightedDegreeLE_of_mem_span {ι : Type*} {f : ι → ℕ × ℕ} {m w n : ℕ}
    (hf : ∀ i, (f i).2 < m ∧ (f i).1 + w * (f i).2 ≤ n) {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun i => (monomialXY (f i) : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w n h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, WeightedDegreeLE.monomialXY (hf i).2⟩
    simp only [monomialXY]
    rw [degree_C_mul_X_pow _ (pow_ne_zero _ X_ne_zero)]
    exact_mod_cast (hf i).1
  | zero => exact ⟨by simp, WeightedDegreeLE.zero⟩
  | add x y _ _ hx hy => exact ⟨(degree_add_le _ _).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨(degree_smul_le _ _).trans_lt hx.1, hx.2.smul c⟩
theorem eq_zero_of_sum_smul_monomialXY_eq_zero' {ι : Type*} [Fintype ι] {f : ι → ℕ × ℕ}
    (hf : Function.Injective f) {c : ι → K}
    (h : ∑ i, c i • (monomialXY (f i) : K[X][Y]) = 0) (i : ι) : c i = 0 := by
  classical
  have := congrArg (fun g : K[X][Y] => (g.coeff (f i).2).coeff (f i).1) h
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, Prod.mk.eta,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
  rwa [Finset.sum_eq_single i (fun j _ hj => if_neg (hf.ne hj)) (by simp), if_pos rfl] at this
theorem exists_simple_point [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic) (hirr : Irreducible Ψ)
    (hder : derivative Ψ ≠ 0) :
    ∃ a b : K, Ψ.evalEval a b = 0 ∧ (derivative Ψ).evalEval a b ≠ 0 := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hres := resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hndvd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (resultant Ψ (derivative Ψ)).roots.toFinset
  have hra : (resultant Ψ (derivative Ψ)).eval a ≠ 0 := fun h0 =>
    ha (Multiset.mem_toFinset.mpr ((mem_roots hres).mpr h0))
  have hmon : (Ψ.map (evalRingHom a)).Monic := hΨ.map _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Ψ.map (evalRingHom a))
    (by rw [degree_eq_natDegree hmon.ne_zero, hΨ.natDegree_map]; exact_mod_cast hdeg)
  have hb' : Ψ.evalEval a b = 0 := by rwa [IsRoot, map_evalRingHom_eval] at hb
  refine ⟨a, b, hb', fun h1 => hra ?_⟩
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Ψ (derivative Ψ) le_rfl le_rfl
    (Or.inl hdeg)
  have := congrArg (evalEval a b) huv
  simpa [evalEval_add, evalEval_mul, evalEval_C, hb', h1] using this.symm
theorem order_branchEval_le {Ψ g : K[X][Y]} (hΨ : Ψ.Monic) {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (hβ : branchEval a β Ψ = 0)
    (hres : resultant Ψ g ≠ 0) :
    (branchEval a β g).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  have := sum_order_le_natDegree_resultant hΨ {(a, b)} (fun _ => β)
    (fun P hP => by
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨hβ0, by rw [← branchEval_apply]; exact hβ⟩) hres
  simpa [branchEval_apply] using this
end Auxiliary
section Construction
noncomputable abbrev monoFin {A m : ℕ} (x : Fin (A + 1) × Fin m) : K[X][Y] :=
  monomialXY ((x.1 : ℕ), (x.2 : ℕ))
theorem injective_val_prod {A m : ℕ} :
    Function.Injective fun x : Fin (A + 1) × Fin m => ((x.1 : ℕ), (x.2 : ℕ)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
private theorem fin_add_mul_le {A m : ℕ} (w : ℕ) (x : Fin (A + 1) × Fin m) :
    (x.1 : ℕ) + w * (x.2 : ℕ) ≤ A + w * (m - 1) := by
  have := x.1.2; have := x.2.2
  have : w * (x.2 : ℕ) ≤ w * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega
private theorem degree_lt_and_weightedDegreeLE_of_mem_span_monoFin {A m : ℕ} (w : ℕ)
    {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun x : Fin (A + 1) × Fin m => (monoFin x : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w (A + w * (m - 1)) h :=
  degree_lt_and_weightedDegreeLE_of_mem_span (f := fun x : Fin (A + 1) × Fin m => (x.1.1, x.2.1))
    (fun x => ⟨x.2.2, fin_add_mul_le w x⟩) hh
noncomputable def frobModel (R D : K[X][Y]) (m : ℕ) (x : ℕ × ℕ) : K[X][Y] :=
  C (X ^ x.1) * R ^ x.2 * D ^ (m - 1 - x.2)
theorem WeightedDegreeLE.frobModel {R D : K[X][Y]} {w r m : ℕ} (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {x : ℕ × ℕ} (hx : x.2 < m) {A : ℕ} (hA : x.1 ≤ A) :
    WeightedDegreeLE w (A + r * (m - 1)) (frobModel R D m x) := by
  have h1 : WeightedDegreeLE w A (Polynomial.C (X ^ x.1) : K[X][Y]) :=
    WeightedDegreeLE.C ((natDegree_X_pow_le _).trans hA)
  refine ((h1.mul (hR.pow x.2)).mul (hD.pow (m - 1 - x.2))).mono (le_of_eq ?_)
  rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_auxiliary {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hm0 : 0 < m) (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a k aV aW : ℕ}
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1))) :
    ∃ v : Fin (aW + 1) × Fin m → K[X][Y],
      (∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β)) ∧
      (∃ ι, v ι ≠ 0) ∧
      ∀ j < k, Ψ ∣ ∑ ι, ((curveDeriv Ψ)^[j] (v ι)) ^ p ^ a *
        frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ)) := by
  classical
  set nV := aV + w * (m - 1)
  set N := p ^ a * (nV + (k - 1) * (w * m)) + (aW + r * (m - 1))
  let vec : ℕ → (Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K[X][Y] := fun j x =>
    ((curveDeriv Ψ)^[j] (monoFin x.2)) ^ p ^ a * frobModel R D m ((x.1.1 : ℕ), (x.1.2 : ℕ))
  let M : Submodule K K[X][Y] := Submodule.span K
    (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) : Finset K[X][Y]) :
      Set K[X][Y])
  let Lj : ℕ → ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K] K[X][Y] := fun j =>
    ((modByMonicHom Ψ).restrictScalars K) ∘ₗ ∑ x, (LinearMap.proj x).smulRight (vec j x)
  have hLj : ∀ j d, Lj j d = (∑ x, d x • vec j x) %ₘ Ψ := by
    intro j d
    simp [Lj, modByMonicHom]
  have hΨw' : WeightedDegreeLE w (w * Ψ.natDegree) Ψ := hm ▸ hΨw
  have hvec : ∀ j < k, ∀ x, WeightedDegreeLE w N (vec j x) := by
    intro j hj x
    have h1 : WeightedDegreeLE w nV (monoFin x.2 : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w x.2)
    have h2 := (WeightedDegreeLE.iterate_curveDeriv hΨw h1 j).pow (p ^ a)
    have h3 := WeightedDegreeLE.frobModel (K := K) hR hD (m := m) (x := ((x.1.1 : ℕ), (x.1.2 : ℕ)))
      x.1.2.2 (A := aW) (by have := x.1.1.2; simp only; omega)
    refine (h2.mul h3).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hmem : ∀ j < k, ∀ d, Lj j d ∈ M := by
    intro j hj d
    rw [hLj]
    have hsum : WeightedDegreeLE w N (∑ x, d x • vec j x) :=
      WeightedDegreeLE.sum _ fun x _ => (hvec j hj x).smul _
    have hred := WeightedDegreeLE.modByMonic hΨ hΨw' hsum
    refine mem_span_monomialXY_of_natDegree_lt ?_ hred.coeff_natDegree_le
    have hΨ1 : Ψ ≠ 1 := fun h => by rw [h, natDegree_one] at hm; omega
    exact (natDegree_modByMonic_lt _ hΨ hΨ1).trans_eq hm
  let L : ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K] (Fin k → M) :=
    LinearMap.pi fun j => (Lj j).codRestrict M (hmem j j.2)
  letI : Module.Free K M := Module.Free.of_divisionRing K M
  letI : Module.Finite K M := Module.Finite.span_finset K _
  have hfin : Module.finrank K (Fin k → M) <
      Module.finrank K ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) := by
    rw [Module.finrank_pi_fintype (R := K) (M := fun _ : Fin k => M),
      Module.finrank_fintype_fun_eq_card]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_prod]
    have hM : Module.finrank K M ≤ (N + 1) * m := by
      refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
      simp
    calc k * Module.finrank K M ≤ k * ((N + 1) * m) := Nat.mul_le_mul_left _ hM
      _ = k * (m * (N + 1)) := by ring
      _ < (m * (aW + 1)) * (m * (aV + 1)) := hcount
      _ = (aW + 1) * m * ((aV + 1) * m) := by ring
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt (K := K)
      (V := ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K))
      (V₂ := Fin k → M) (f := L)
    exact hfin
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdvd : ∀ j < k, Ψ ∣ ∑ x, d x • vec j x := by
    intro j hj
    have h0 := congrArg (fun f : Fin k → M => ((f ⟨j, hj⟩ : M) : K[X][Y]))
      (LinearMap.mem_ker.mp hd)
    have h1 : Lj j d = 0 := by simpa [L] using h0
    rw [hLj] at h1
    exact (modByMonic_eq_zero_iff_dvd hΨ).mp h1
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ p ^ a = x := pow_iterateFrobeniusEquiv_symm p a
  let v : Fin (aW + 1) × Fin m → K[X][Y] := fun ι => ∑ β, fr.symm (d (ι, β)) • monoFin β
  refine ⟨v, fun ι => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_, fun j hj => ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hd0
    refine ⟨x.1, fun h0 => hx ?_⟩
    have := eq_zero_of_sum_smul_monomialXY_eq_zero' (K := K) injective_val_prod h0 x.2
    rwa [Prod.mk.eta, map_eq_zero_iff _ fr.symm.injective] at this
  · convert hdvd j hj using 1
    rw [show (∑ x, d x • vec j x) = ∑ ι, ∑ β, d (ι, β) • vec j (ι, β) from
      Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [v, vec, ← Module.End.coe_pow, map_sum, map_smul, sum_pow_char_pow, _root_.smul_pow, hfr,
      Finset.sum_mul, smul_mul_assoc]
theorem resultant_ne_zero_auxiliary [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) {b aV aW : ℕ} (hV : m * (aV + w * (m - 1)) < p ^ b)
    (v : Fin (aW + 1) × Fin m → K[X][Y])
    (hv : ∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β))
    (hv0 : ∃ ι, v ι ≠ 0) :
    resultant Ψ (∑ ι, v ι * monoFin ι ^ p ^ b) ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, h0, h1⟩ := exists_simple_point hΨ hirr hder
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_powerSeries_root_of_simple_root hΨ h0 h1
  have hβ' : branchEval a₀ β₀ Ψ = 0 := by rw [branchEval_apply]; exact hβ
  set ι₀ := branchEval a₀ β₀
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have key : ∀ h : K[X][Y], h ≠ 0 → h.degree < m →
      ι₀ h ≠ 0 ∧ (ι₀ h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := by
    intro h hh hlt
    have hres : resultant Ψ h ≠ 0 := by
      refine resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg fun hd => ?_
      have h1 := natDegree_le_of_dvd hd hh
      have h2 := (natDegree_lt_iff_degree_lt hh).mpr hlt
      omega
    have hord := order_branchEval_le hΨ hβ₀ hβ' hres
    refine ⟨fun h0' => ?_, hord⟩
    rw [h0', PowerSeries.order_zero] at hord
    exact absurd hord (by simp)
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  let ι₀L : K[X][Y] →ₗ[K] PowerSeries K :=
    { toFun := ι₀, map_add' := map_add ι₀, map_smul' := branchEval_smul a₀ β₀ }
  set V := Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => (monoFin β : K[X][Y]))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set U := V.map ι₀L
  have hspanV : ∀ h ∈ V, h.degree < m ∧ WeightedDegreeLE w (aV + w * (m - 1)) h :=
    fun h hh => degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w hh
  have hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ b : ℕ) := by
    intro u hu hu0
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    have hh0 : h ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
    obtain ⟨hlt, hw⟩ := hspanV h hh
    have hb : (resultant Ψ h).natDegree ≤ m * (aV + w * (m - 1)) :=
      (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hw).trans_eq (by rw [hm])
    calc (ι₀L h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := (key h hh0 hlt).2
      _ ≤ ((m * (aV + w * (m - 1)) : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ < ((p ^ b : ℕ) : ℕ∞) := by exact_mod_cast hV
  have hy : LinearIndependent K fun ι : Fin (aW + 1) × Fin m => ι₀ (monoFin ι) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hc' : ι₀ (∑ ι, c ι • monoFin ι) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => branchEval_smul a₀ β₀ (c i) (monoFin i)]
      exact hc
    by_cases hz : ∑ ι, c ι • (monoFin ι : K[X][Y]) = 0
    · exact eq_zero_of_sum_smul_monomialXY_eq_zero' injective_val_prod hz i
    · have hlt := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w
        (h := ∑ ι, c ι • monoFin ι) (Submodule.sum_mem _ fun ι _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩))).1
      exact absurd hc' (key _ hz hlt).1
  intro hres0
  have hdvd : Ψ ∣ ∑ ι, v ι * monoFin ι ^ p ^ b := by
    by_contra hnd
    exact resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hnd hres0
  have hzero : ∑ ι, ι₀ (v ι) * ι₀ (monoFin ι) ^ p ^ b = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have := congrArg ι₀ ht
    simpa [map_sum, map_mul, map_pow, hβ'] using this
  obtain ⟨ι, hι⟩ := hv0
  have := PowerSeries.eq_zero_of_sum_mul_pow_eq_zero p b U hU hy
    (u := fun ι => ι₀ (v ι)) (fun ι => Submodule.mem_map_of_mem (hv ι)) hzero ι
  exact (key _ hι (hspanV _ (hv ι)).1).1 this
theorem card_mul_le_of_stepanov [IsAlgClosed K] {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a b k aV aW : ℕ} (hk : k ≤ p)
    (hkq : k * p ^ a ≤ p ^ (a + b)) (hV : m * (aV + w * (m - 1)) < p ^ b)
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1)))
    (S : Finset (K × K))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + b) = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
      D.evalEval P.1 P.2 * P.2 ^ p ^ (a + b) = R.evalEval P.1 P.2) :
    k * S.card ≤ m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hm0 : 0 < m := by omega
  obtain ⟨v, hv, hv0, hE⟩ := exists_auxiliary p hΨ hm hm0 hΨw hR hD hcount
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ ι, v ι * monoFin ι ^ p ^ b := ⟨_, rfl⟩
  have hres : resultant Ψ g ≠ 0 :=
    hg ▸ resultant_ne_zero_auxiliary p hΨ hirr hder hm hΨw hV v hv hv0
  choose! βf hβf using fun P (hP : P ∈ S) =>
    exists_powerSeries_root_of_simple_root hΨ (hS P hP).1 (hS P hP).2.1
  have hord : ∀ P ∈ S, (k : ℕ∞) ≤ (branchEval P.1 (βf P) g).order := by
    intro P hP
    obtain ⟨h0, h1, hq, hD0, hRD⟩ := hS P hP
    have hβ : branchEval P.1 (βf P) Ψ = 0 := by rw [branchEval_apply]; exact (hβf P hP).2
    rw [hg]
    refine le_order_branchEval_sum_mul_pow p (hβf P hP).1 hβ h1 v (fun ι => monoFin ι)
      (fun ι => frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ))) hk hkq
      (lam := D.evalEval P.1 P.2 ^ (m - 1)) (pow_ne_zero _ hD0) (fun ι => ?_) (fun j hj => ?_)
    · have hl : (ι.2 : ℕ) + (m - 1 - ι.2) = m - 1 := by have := ι.2.2; omega
      simp only [frobModel, monoFin, monomialXY, evalEval_mul, evalEval_pow, evalEval_C,
        eval_pow, eval_X, evalEval_X, ← hRD, mul_pow, ← pow_mul]
      have hD' : D.evalEval P.1 P.2 ^ (m - 1) =
          D.evalEval P.1 P.2 ^ (ι.2 : ℕ) * D.evalEval P.1 P.2 ^ (m - 1 - ι.2) := by
        rw [← pow_add, hl]
      rw [pow_mul' P.1, hq, mul_comm (ι.2 : ℕ) (p ^ (a + b)), hD']
      ring
    · obtain ⟨t, ht⟩ := hE j hj
      rw [ht, evalEval_mul, h0, zero_mul]
  have hsum := sum_order_le_natDegree_resultant hΨ S βf hβf hres
  simp only [← branchEval_apply] at hsum
  have hlow : (S.card • (k : ℕ∞)) ≤ ∑ P ∈ S, (branchEval P.1 (βf P) g).order :=
    Finset.card_nsmul_le_sum S _ _ hord
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  have hgw : WeightedDegreeLE w (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) g := by
    rw [hg]
    refine WeightedDegreeLE.sum _ fun ι _ => ?_
    have h1 := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w (hv ι)).2
    have h2 : WeightedDegreeLE w (aW + w * (m - 1)) (monoFin ι : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w ι)
    exact h1.mul (h2.pow _)
  have hdegR : (resultant Ψ g).natDegree ≤
      m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) :=
    (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hgw).trans_eq (by rw [hm])
  have h1 : ((S.card * k : ℕ) : ℕ∞) ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
    refine le_trans (le_of_eq ?_) (hlow.trans hsum)
    simp [nsmul_eq_mul]
  have h2 : S.card * k ≤ (resultant Ψ g).natDegree := ENat.coe_le_coe.mp h1
  rw [mul_comm k]
  exact h2.trans hdegR
end Construction
end Polynomial.Bivariate
end CurveSource12
section CurveSource13
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem card_le_mul_of_frobenius {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {q : ℕ} (hq : 1 < q)
    (S : Finset (K × K)) (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ P.1 ^ q = P.1) :
    S.card ≤ q * Ψ.natDegree := by
  classical
  have hX : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (card_le_card_mul_of_fibres (X ^ q - X : K[X]).roots.toFinset S
    (fun a => Ψ.map (evalRingHom a)) (D := Ψ.natDegree) (fun P hP => ⟨?_, ?_, ?_⟩)
    (fun a _ => natDegree_map_le)).trans (Nat.mul_le_mul_right _ ?_)
  · refine Multiset.mem_toFinset.mpr ((mem_roots hX).mpr ?_)
    simp [(hS P hP).2]
  · exact (hΨ.map _).ne_zero
  · rw [IsRoot, map_evalRingHom_eval]
    exact (hS P hP).1
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)
private theorem mul_div_bounds {m : ℕ} (hm : 0 < m) (n : ℕ) :
    m * (n / m) ≤ n ∧ n < m * (n / m) + m :=
  ⟨Nat.mul_div_le _ _, by simpa [mul_add_one] using Nat.lt_mul_div_succ n hm⟩
theorem exists_stepanov_parameters (m w r : ℕ) (hm : 0 < m) :
    ∃ σ₀ C₀ : ℕ, ∀ ρ σ k : ℕ, 1 ≤ k → 1 ≤ ρ → k ^ 2 * ρ ≤ σ → σ₀ ≤ σ → ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      k * (m * (ρ * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤ k * ρ * σ + σ * C₀ := by
  set A := m * (w * (m - 1) + 1)
  set c := A + w * m ^ 2 + 1
  set B := c + m * (r * m + 1)
  refine ⟨max (2 * (A * (c + 1)) + 1) (4 * B ^ 2), 1 + c + m * (w * (m - 1)), ?_⟩
  intro ρ σ k hk hρ1 hkρ hσ
  obtain ⟨hσ1, hσ2⟩ := max_le_iff.mp hσ
  have hk2 : k ^ 2 ≤ σ := le_trans (Nat.le_mul_of_pos_right _ hρ1) hkρ
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hρ : k * ρ ≤ σ := le_trans (Nat.mul_le_mul_right _ hkk) hkρ
  have hAc : A ≤ A * (c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨hmt1, hmt2⟩ := mul_div_bounds hm (σ - 1)
  set t := (σ - 1) / m
  have ht3 : w * (m - 1) + 1 ≤ t := (Nat.le_div_iff_mul_le hm).mpr (by
    have : (w * (m - 1) + 1) * m = A := by
      simp only [A]
      ring
    omega)
  obtain ⟨hmw1, hmw2⟩ := mul_div_bounds hm (k * ρ + c)
  set aW := (k * ρ + c) / m
  have htu : t - w * (m - 1) + w * (m - 1) = t := Nat.sub_add_cancel (by omega)
  refine ⟨t - w * (m - 1), aW, ?_, ?_, ?_⟩
  · rw [htu]
    omega
  · rw [htu]
    have hkB : 2 * (k * B) ≤ σ := by
      have : (2 * (k * B)) ^ 2 ≤ σ ^ 2 := by
        calc (2 * (k * B)) ^ 2 = k ^ 2 * (4 * B ^ 2) := by ring
          _ ≤ σ * σ := Nat.mul_le_mul hk2 hσ2
          _ = σ ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    set Yv := m * (t - w * (m - 1) + 1)
    have hY : σ ≤ Yv + A := by
      have hu : (t - w * (m - 1) + 1) + (w * (m - 1) + 1) = t + 2 := by omega
      have h' : Yv + A = m * t + 2 * m := by
        simp only [Yv, A]
        rw [← mul_add, hu]
        ring
      omega
    have hwm : (k - 1) * (w * m) * (k * m * ρ) ≤ σ * (w * m ^ 2) := by
      calc (k - 1) * (w * m) * (k * m * ρ) ≤ k * (w * m) * (k * m * ρ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = (k ^ 2 * ρ) * (w * m ^ 2) := by ring
        _ ≤ σ * (w * m ^ 2) := Nat.mul_le_mul_right _ hkρ
    have hrm : k * m * (r * (m - 1)) ≤ k * m * (r * m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have e1 : k * ρ * (m * t) + k * ρ ≤ k * ρ * σ := by
      have := Nat.mul_le_mul_left (k * ρ) (show m * t + 1 ≤ σ by omega)
      rwa [mul_add, mul_one] at this
    have e2 : k * (m * aW) ≤ k * (k * ρ) + k * c := by
      have := Nat.mul_le_mul_left k hmw1
      rwa [mul_add] at this
    have e3 : k * (k * ρ) ≤ σ := by
      have : k * (k * ρ) = k ^ 2 * ρ := by ring
      omega
    have expand : k * (m * (ρ * (t + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) =
        k * ρ * (m * t) + (k - 1) * (w * m) * (k * m * ρ) + k * (m * aW) +
          k * m * (r * (m - 1)) + k * m := by ring
    have hrhs : k * ρ * σ + c * σ + σ ≤ (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
      have h := Nat.mul_le_mul_left (k * ρ + c + 1) hY
      have e : (k * ρ + c + 1) * (Yv + A) = (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
        ring
      have e' : (k * ρ + c + 1) * σ = k * ρ * σ + c * σ + σ := by ring
      omega
    have h1 : k * ρ * A ≤ σ * A := Nat.mul_le_mul_right _ hρ
    have hB : k * B = k * c + k * m * (r * m) + k * m := by simp only [B]; ring
    have hcA : A * (c + 1) = c * A + A := by ring
    have hcσ : c * σ = σ * A + σ * (w * m ^ 2) + σ := by simp only [c]; ring
    rw [expand]
    calc _ < (k * ρ + c + 1) * Yv := by omega
      _ ≤ m * (aW + 1) * Yv := Nat.mul_le_mul_right _ hmw2
  · rw [htu]
    have hmt : m * t ≤ σ := by omega
    calc m * (t + σ * (aW + w * (m - 1))) = m * t + σ * (m * aW) + σ * (m * (w * (m - 1))) := by
          ring
      _ ≤ σ + σ * (k * ρ + c) + σ * (m * (w * (m - 1))) := by
          gcongr
      _ = k * ρ * σ + σ * (1 + c + m * (w * (m - 1))) := by ring
theorem exists_stepanov_k (p e : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ k ^ 2 * p ^ (e / 2) ≤ p ^ (e - e / 2) ∧
      p ^ (e - e / 2) ≤ 4 * k ^ 2 * p ^ (e / 2) := by
  have hp2 := hp.two_le
  rcases Nat.even_or_odd e with he | he
  · have h : e - e / 2 = e / 2 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [h]
    exact ⟨1, le_rfl, by omega, by simp, by nlinarith [Nat.one_le_pow (e / 2) p (by omega)]⟩
  · have hb : e - e / 2 = e / 2 + 1 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [hb, pow_succ]
    have hk1 : 1 ≤ Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
    have hk2 : Nat.sqrt p ^ 2 ≤ p := Nat.sqrt_le' p
    have hk3 : p < (Nat.sqrt p + 1) ^ 2 := Nat.lt_succ_sqrt' p
    refine ⟨Nat.sqrt p, hk1, Nat.sqrt_le_self p, ?_, ?_⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ hk2
    · have : p ≤ 4 * Nat.sqrt p ^ 2 := by nlinarith
      calc p ^ (e / 2) * p ≤ p ^ (e / 2) * (4 * Nat.sqrt p ^ 2) := Nat.mul_le_mul_left _ this
        _ = 4 * Nat.sqrt p ^ 2 * p ^ (e / 2) := by ring
theorem exists_card_le_add_mul_sqrt (m w r : ℕ) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ),
      0 < e → ∀ Ψ R D : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE w (w * m) Ψ → WeightedDegreeLE w r R →
      WeightedDegreeLE w r D → ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        P.1 ^ p ^ e = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
        D.evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun K _ _ p _ _ e he Ψ R D hΨ hirr _ hm _ _ _ S hS => ?_⟩
    simpa [eq_one_of_monic_natDegree_zero hΨ hm] using hirr.not_isUnit
  obtain ⟨σ₀, C₀, hpar⟩ := exists_stepanov_parameters m w r hm
  refine ⟨max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀), fun K _ _ p _ _ e he Ψ R D hΨ hirr hder hmΨ
    hΨw hR hD S hS => ?_⟩
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have hp := (Fact.out : p.Prime)
  set a := e / 2
  set b := e - e / 2
  have hab : e = a + b := by omega
  obtain ⟨k, hk1, hkp, hkρ, hkσ⟩ := exists_stepanov_k p e hp
  set ρ := p ^ a
  set σ := p ^ b
  have hρ1 : 1 ≤ ρ := Nat.one_le_pow _ _ hp.pos
  have hq : (p : ℝ) ^ e = (ρ : ℝ) * σ := by
    rw [hab, pow_add]
    simp [ρ, σ]
  by_cases hσ : σ₀ ≤ σ
  · obtain ⟨aV, aW, hV, hcount, hfin⟩ := hpar ρ σ k hk1 hρ1 hkρ hσ
    have hkq : k * p ^ a ≤ p ^ (a + b) := by
      rw [pow_add]
      calc k * p ^ a ≤ k ^ 2 * p ^ a := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero k)
        _ ≤ σ := hkρ
        _ ≤ p ^ a * σ := Nat.le_mul_of_pos_left _ hρ1
    have hmain : k * S.card ≤ k * ρ * σ + σ * C₀ :=
      (card_mul_le_of_stepanov p hΨ hirr hder hmΨ hΨw hR hD hkp hkq hV hcount S
        (by rwa [← hab])).trans hfin
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hσk : (σ : ℝ) ≤ 2 * k * √((p : ℝ) ^ e) := by
      rw [show (2 * k * √((p : ℝ) ^ e) : ℝ) = √((2 * k) ^ 2 * (p : ℝ) ^ e) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hq]
      have h1 : (σ : ℝ) ≤ 4 * k ^ 2 * ρ := by exact_mod_cast hkσ
      have h2 : (0 : ℝ) ≤ σ := by positivity
      nlinarith
    have hcard : (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := by
      have h : (k : ℝ) * S.card ≤ k * ρ * σ + σ * C₀ := by exact_mod_cast hmain
      have e : (ρ : ℝ) * σ + C₀ * (σ / k) = (k * ρ * σ + σ * C₀) / k := by
        field_simp
      rw [e, le_div_iff₀ hk0]
      linarith
    calc (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := hcard
      _ ≤ ρ * σ + C₀ * (2 * √((p : ℝ) ^ e)) := by
          gcongr
          rw [div_le_iff₀ hk0]
          linarith
      _ = (p : ℝ) ^ e + (2 * C₀) * √((p : ℝ) ^ e) := by rw [hq]; ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_left _ _
  · push Not at hσ
    have hq1 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
    have htriv := card_le_mul_of_frobenius hΨ hq1 S fun P hP => ⟨(hS P hP).1, (hS P hP).2.2.1⟩
    rw [hmΨ] at htriv
    have hρσ : ρ ≤ σ := Nat.pow_le_pow_right hp.pos (by omega)
    have hsq : (p : ℝ) ^ e ≤ σ₀ * √((p : ℝ) ^ e) := by
      have hσ0 : (0 : ℝ) ≤ σ := by positivity
      have h1 : (p : ℝ) ^ e ≤ (σ : ℝ) ^ 2 := by
        rw [hq, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hρσ) hσ0
      have h2 : √((p : ℝ) ^ e) ≤ σ₀ :=
        ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hσ0)).trans (by exact_mod_cast hσ.le)
      calc (p : ℝ) ^ e = √((p : ℝ) ^ e) * √((p : ℝ) ^ e) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ σ₀ * √((p : ℝ) ^ e) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc (S.card : ℝ) ≤ (p : ℝ) ^ e * m := by exact_mod_cast htriv
      _ = (p : ℝ) ^ e + (m - 1) * (p : ℝ) ^ e := by ring
      _ ≤ (p : ℝ) ^ e + (m - 1) * (σ₀ * √((p : ℝ) ^ e)) := by
          gcongr
      _ = (p : ℝ) ^ e + ((m - 1) * σ₀) * √((p : ℝ) ^ e) := by ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_right _ _
end Polynomial.Bivariate
end CurveSource13
section CurveSource14
open Polynomial Finset
open scoped Polynomial.Bivariate Nat
namespace Polynomial.Bivariate
theorem le_of_twisted_counts {ι : Type*} (I : Finset ι) (s e f : ι → ℝ) {q U M n D μ : ℝ}
    (hs : ∀ i ∈ I, s i ≤ e i * q + U) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ μ)
    (hsum : ∑ i ∈ I, s i = M * n) (hn : q - D ≤ n) (he : ∑ i ∈ I, e i = M)
    (hfe : ∑ i ∈ I, f i * e i = M) (hU : 0 ≤ U) (_hq : 0 ≤ q) (hM : 0 ≤ M) (hμ : 0 ≤ μ) :
    M * q - μ * (I.card * U + M * D) ≤ ∑ i ∈ I, f i * s i := by
  set t : ι → ℝ := fun i => e i * q + U - s i
  have ht0 : ∀ i ∈ I, 0 ≤ t i := fun i hi => by simp only [t]; linarith [hs i hi]
  have hsumt : ∑ i ∈ I, t i ≤ I.card * U + M * D := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, he,
      Finset.sum_const, nsmul_eq_mul, hsum]
    nlinarith
  have hft : ∑ i ∈ I, f i * t i ≤ μ * ∑ i ∈ I, t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hf i hi).2 (ht0 i hi)
  have hfU : 0 ≤ ∑ i ∈ I, f i * U := Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi).1 hU
  have hfs : ∑ i ∈ I, f i * s i = q * M + ∑ i ∈ I, f i * U - ∑ i ∈ I, f i * t i := by
    simp only [t, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ i ∈ I, f i * (e i * q) = q * ∑ i ∈ I, f i * e i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hfe]
    ring
  rw [hfs]
  nlinarith [mul_le_mul_of_nonneg_left hsumt hμ]
theorem fiber_twisted_count {m : ℕ} {X : Type*} (𝒪 : Finset X)
    (Z : X → Equiv.Perm (Fin m) → Prop) [∀ Ψ π, Decidable (Z Ψ π)]
    (hZ : ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z Ψ π) (α : Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card = m ! ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      m ! * (univ.filter fun i => α i = i).card := by
  classical
  have hconj : ∀ π τ : Equiv.Perm (Fin m), α * π = π * τ ↔ τ = π⁻¹ * α * π := fun π τ => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have hone : ∀ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) = 1 := by
    intro π
    obtain ⟨Ψ, ⟨hΨ, hZΨ⟩, huniq⟩ := hZ π
    rw [Finset.sum_eq_single Ψ (fun Ψ' hΨ' hne => if_neg fun h => hne (huniq Ψ' ⟨hΨ', h⟩))
      (fun h => absurd hΨ h), if_pos hZΨ]
  have key : ∀ (w : Equiv.Perm (Fin m) → ℕ),
      ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
        (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      ∑ π : Equiv.Perm (Fin m), w (π⁻¹ * α * π) := by
    intro w
    calc ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
          (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card
        = ∑ Ψ ∈ 𝒪, ∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := by
          refine Finset.sum_congr rfl fun Ψ _ => ?_
          simp only [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := Finset.sum_comm
      _ = _ := ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [hconj, mul_ite, mul_one, mul_zero]
    have : ∀ Ψ ∈ 𝒪, (∑ τ : Equiv.Perm (Fin m),
        if Z Ψ π ∧ τ = π⁻¹ * α * π then w τ else 0) = if Z Ψ π then w (π⁻¹ * α * π) else 0 := by
      intro Ψ _
      by_cases h : Z Ψ π <;> simp [h]
    rw [Finset.sum_congr rfl this]
    calc ∑ Ψ ∈ 𝒪, (if Z Ψ π then w (π⁻¹ * α * π) else 0)
        = w (π⁻¹ * α * π) * ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Ψ _ => by split_ifs <;> simp
      _ = w (π⁻¹ * α * π) := by rw [hone, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_one] using key fun _ => 1
  · rw [key fun τ => (univ.filter fun i => τ i = i).card]
    simp only [GaloisResolventFactors.card_fixed_conj, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
theorem exists_eq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {p : K[X]}, p.Monic → p.natDegree = n → ∃ b : Fin n → K, p = ∏ i, (X - C (b i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    exact ⟨Fin.elim0, by rw [eq_one_of_monic_natDegree_zero hp hn]; simp⟩
  | succ n ih =>
    intro p hp hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr hr
    have hmon' : p'.Monic := by
      have := hp; rw [hp'] at this; exact (monic_X_sub_C r).of_mul_monic_left this
    have hdeg' : p'.natDegree = n := by
      have := congrArg natDegree hp'
      rw [(monic_X_sub_C r).natDegree_mul hmon', natDegree_X_sub_C, hn] at this
      omega
    obtain ⟨b, hb⟩ := ih hmon' hdeg'
    exact ⟨Fin.cons r b, by rw [Fin.prod_univ_succ, Fin.cons_zero, hp', hb]; simp⟩
variable {Ω : Type*} [Field Ω]
theorem exists_fibre_labelling [IsAlgClosed Ω] {m : ℕ} {f : Polynomial (Polynomial Ω)} (hf : f.Monic)
    (hm : f.natDegree = m) (c : Fin m → Ω) {α : Ω}
    (hα : (resolventDisc f fun i => C (c i)).eval α ≠ 0) :
    ∃ b : Fin m → Ω, f.map (evalRingHom α) = ∏ i, (X - C (b i)) ∧ Function.Injective b ∧
      Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) ∧
      (galoisResolvent f fun i => C (c i)).map (evalRingHom α) =
        ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c i * b (π i))) ∧
      ∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c i)) τ).evalEval α
        (∑ i, c i * b (π i)) =
          (resolventDisc f fun i => C (c i)).eval α * ∑ i, c i * b ((π * τ) i) := by
  classical
  have hmon : (f.map (evalRingHom α)).Monic := hf.map _
  obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m hmon (by rw [hf.natDegree_map, hm])
  obtain ⟨h1, h2, h3⟩ := galoisResolvent_spec f (fun i => C (c i)) (evalRingHom α) b hb
  simp only [coe_evalRingHom, eval_C] at h1 h2 h3
  have hu : Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) := by
    intro π π' h
    by_contra hne
    apply hα
    rw [h2]
    refine Finset.prod_eq_zero (Finset.mem_univ π) (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩) ?_)
    exact sub_eq_zero.mpr h
  refine ⟨b, hb, fun i j hij => ?_, hu, h1, fun τ π => ?_⟩
  · by_contra hne
    have := @hu 1 (Equiv.swap i j) (by
      simp only [Equiv.Perm.one_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Equiv.swap_apply_right, hij]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj])
    exact hne (by simpa using congrArg (· i) this.symm |>.symm)
  · have := h3 τ π
    rw [← map_evalRingHom_eval, this]
theorem exists_frobenius_perm {m : ℕ} {f : Polynomial (Polynomial Ω)} (fr : Ω ≃+* Ω)
    (hfr : f.map (mapRingHom (fr : Ω →+* Ω)) = f) {α : Ω} (hα : fr α = α) {b : Fin m → Ω}
    (hb : f.map (evalRingHom α) = ∏ i, (X - C (b i))) (hbinj : Function.Injective b)
    (c : Fin m → Ω) (hc : ∀ i, fr (c i) = c i) :
    ∃ πa : Equiv.Perm (Fin m), (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c i * b (π i)) = ∑ i, c i * b ((πa * π) i) := by
  classical
  have hP : (f.map (evalRingHom α)).map (fr : Ω →+* Ω) = f.map (evalRingHom α) := by
    conv_rhs => rw [← hfr]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext h <;> simp [hα]
  have hroot : ∀ i, ∃ j, b j = fr (b i) := by
    intro i
    have h0 : (f.map (evalRingHom α)).eval (fr (b i)) = 0 := by
      have h := eval_map_apply (p := f.map (evalRingHom α)) (f := (fr : Ω →+* Ω)) (b i)
      rw [hP] at h
      rw [show fr (b i) = (fr : Ω →+* Ω) (b i) from rfl, h, hb]
      simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [hb, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  choose σ hσ using hroot
  have hinj : Function.Injective σ := fun i j h => hbinj (fr.injective (by rw [← hσ, ← hσ, h]))
  let πa := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨πa, fun i => hσ i, fun π => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hc, Equiv.Perm.mul_apply]
  exact congrArg _ (hσ (π i)).symm
open scoped Classical in
theorem card_le_of_twisted_points [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {e : ℕ}
    (fr : Ω ≃+* Ω) (hfr : ∀ x, fr x = x ^ p ^ e) {Ψ R : Polynomial (Polynomial Ω)} {Δ : Polynomial Ω}
    (hirr : Irreducible Ψ) {Dz : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ S : Finset (Ω × Ω), (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧
        (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧ P.1 ^ p ^ e = P.1 ∧
        (Polynomial.C Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 ≠ 0 ∧
        (Polynomial.C Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e))
    (hΨD : ∀ j, (Ψ.coeff j).natDegree ≤ Dz) (hΨn : Ψ.natDegree ≤ Dz)
    (hGD : ∀ j, ((twistedComp (fr : Ω →+* Ω) Ψ R Δ).coeff j).natDegree ≤ Dz)
    (hGn : (twistedComp (fr : Ω →+* Ω) Ψ R Δ).natDegree ≤ Dz)
    (S : Finset (Ω × Ω))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ R.evalEval P.1 P.2 = Δ.eval P.1 * fr P.2)
    (hG : ∀ P ∈ S, (twistedComp (fr : Ω →+* Ω) Ψ R Δ).evalEval P.1 P.2 = 0) :
    (S.card : ℝ) ≤ (if Ψ ∣ twistedComp (fr : Ω →+* Ω) Ψ R Δ then 1 else 0) * (p : ℝ) ^ e +
      (C * √((p : ℝ) ^ e) + 2 * Dz ^ 3) := by
  classical
  have hsq : 0 ≤ C * √((p : ℝ) ^ e) := mul_nonneg hC0 (Real.sqrt_nonneg _)
  split_ifs with hdvd
  · have := hC S fun P hP => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hS P hP
      refine ⟨h0, h1, by rw [← hfr]; exact h2, by simpa [evalEval_C] using h3, ?_⟩
      rw [h4, evalEval_C, hfr]
    have h2 : (0 : ℝ) ≤ 2 * Dz ^ 3 := by positivity
    linarith
  · have := card_le_of_evalEval_eq_zero_of_not_dvd hirr hdvd hΨD hGD hΨn hGn S
      fun P hP => ⟨(hS P hP).1, hG P hP⟩
    have h1 : (S.card : ℝ) ≤ 2 * Dz ^ 3 := by exact_mod_cast this
    linarith
theorem global_twisted_count {m : ℕ} {A X : Type*} (good : Finset A) (𝒪 : Finset X)
    (Z : A → X → Equiv.Perm (Fin m) → Prop) [∀ a Ψ π, Decidable (Z a Ψ π)]
    (hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π) (πF : A → Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card = m ! * good.card ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      m ! * ∑ a ∈ good, (univ.filter fun i => πF a i = i).card := by
  classical
  have hsplit : ∀ Ψ τ, ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
      Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      ∑ a ∈ good, (univ.filter fun π => Z a Ψ π ∧ πF a * π = π * τ).card := by
    intro Ψ τ
    rw [Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  simp only [hsplit, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm, (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).1, mul_one]
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    exact (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).2
theorem sub_mul_sqrt_le_of_twisted_counts {M m q S N I C B D s : ℝ} (hM : 0 < M) (hm : 0 ≤ m)
    (hs : 1 ≤ s) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hI : I ≤ M * M)
    (key : M * q - m * (I * (C * s + B) + M * D) ≤ M * S) (hSN : S ≤ N) :
    q - (m * M * C + m * M * B + m * D + M) * s ≤ N := by
  have hU : 0 ≤ C * s + B := by positivity
  have h2 : m * (I * (C * s + B) + M * D) ≤ m * (M * M * (C * s + B) + M * D) := by
    gcongr
  have h3 : M * (q - m * (M * (C * s + B) + D)) ≤ M * S := by nlinarith
  have h4 : q - m * (M * (C * s + B) + D) ≤ S := le_of_mul_le_mul_left h3 hM
  have h5 : m * (M * (C * s + B) + D) ≤ (m * M * C + m * M * B + m * D + M) * s := by
    have : 0 ≤ m * M * B + m * D := by positivity
    nlinarith
  linarith
universe u
theorem exists_card_ge_of_monic (m : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (g : F[X][Y]), g.Monic → g.natDegree = m →
      WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun F _ _ g hg hgm _ _ hirr => ?_⟩
    exact (hirr.not_isUnit
      (by rw [eq_one_of_monic_natDegree_zero hg hgm, Polynomial.map_one]; exact isUnit_one)).elim
  obtain ⟨D, hD⟩ := exists_natDegree_resolvent_le.{u} m m
  set M := m.factorial
  set T := D + M
  set r := D + T * D
  choose Cf hCf using fun j => exists_card_le_add_mul_sqrt.{u} j T r
  set Cmax : ℝ := ∑ j ∈ range (M + 1), |Cf j|
  set Dz : ℕ := M * (D + D) + T + M * D + M
  set B : ℝ := 2 * (Dz : ℝ) ^ 3
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨m * M * Cmax + m * M * B + m * D + M, fun F _ _ g hg hgm hgw hgd hirr => ?_⟩
  set q := Fintype.card F
  have hsq0 : (0 : ℝ) ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hncard0 : (0 : ℝ) ≤ ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by positivity
  by_cases hq : q ≤ M ^ 2
  ·
    have h1 : √(q : ℝ) ≤ M := by
      rw [show (M : ℝ) = √((M : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
    have h2 : (q : ℝ) = √(q : ℝ) * √(q : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    have h3 : 0 ≤ (m * M * Cmax + m * M * B + m * D : ℝ) := by positivity
    nlinarith
  push Not at hq
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  set alg := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  have : PerfectRing (AlgebraicClosure F) p := PerfectField.toPerfectRing p
  set e : ℕ := (n : ℕ)
  have he : 0 < e := n.pos
  have hqe : q = p ^ e := hcard
  set fr := iterateFrobeniusEquiv (AlgebraicClosure F) p e
  have hfrx : ∀ x, fr x = x ^ p ^ e := fun x => iterateFrobeniusEquiv_def _ p e x
  have hfrφ : ∀ a : F, fr (alg a) = alg a := fun a => by
    rw [hfrx, ← map_pow, ← hqe, FiniteField.pow_card]
  set f : (AlgebraicClosure F)[X][Y] := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : Function.Injective (mapRingHom alg) := Polynomial.map_injective _ alg.injective
  have hfm : f.natDegree = m := by rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfcoeff : ∀ j, (f.coeff j).natDegree ≤ m := fun j => by
    rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hgm ▸ hgw.coeff_natDegree_le j)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hinjX).mpr hgd
  have hfsep : (f.map (algebraMap (AlgebraicClosure F)[X]
      (FractionRing (AlgebraicClosure F)[X]))).Separable := by
    have hirrK := (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (AlgebraicClosure F)[X])).mp hirr
    refine (Polynomial.separable_iff_derivative_ne_zero hirrK).mpr ?_
    rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr hfd
  have hfr : f.map (mapRingHom (fr : AlgebraicClosure F →+* AlgebraicClosure F)) = f := by
    simp only [f, Polynomial.map_map, mapRingHom_comp]
    congr 2
    exact RingHom.ext hfrφ
  set S0 : Finset (AlgebraicClosure F)[X] := univ.image fun a : F => (C (alg a) : _)
  have hS0 : S0.card = q :=
    Finset.card_image_of_injective _ fun a b h => alg.injective (C_injective h)
  obtain ⟨c0, hc0S, hΔ0⟩ := exists_resolventDisc_ne_zero f hf hfm hfsep S0 (by rw [hS0]; exact hq)
  have hac : ∀ i, ∃ a : F, (C (alg a) : (AlgebraicClosure F)[X]) = c0 i := fun i => by
    simpa [S0] using hc0S i
  choose ac hac using hac
  set c' : Fin m → AlgebraicClosure F := fun i => alg (ac i)
  have hc0 : c0 = fun i => C (c' i) := _root_.funext fun i => (hac i).symm
  rw [hc0] at hΔ0
  have hc' : ∀ i, fr (c' i) = c' i := fun i => hfrφ _
  obtain ⟨𝒪, h𝒪, hprod, hcnt1, hcnt2⟩ :=
    exists_factors_galoisResolvent f hf hfm hirr hfsep fr hfr c' hc' hΔ0
  obtain ⟨hΦD, hΔD, hRD⟩ := hD _ f c' hf hfm hfcoeff
  set Φ := galoisResolvent f fun i => C (c' i)
  set Δ := resolventDisc f fun i => C (c' i)
  set good : Finset F := univ.filter fun a => Δ.eval (alg a) ≠ 0
  have hgood : (q : ℝ) - D ≤ good.card := by
    have hbad : (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card ≤ D := by
      refine (Finset.card_le_card_of_injOn alg (t := Δ.roots.toFinset) (fun a ha => ?_)
        alg.injective.injOn).trans ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans hΔD))
      have ha' := (Finset.mem_filter.mp ha).2
      push Not at ha'
      exact Multiset.mem_toFinset.mpr ((mem_roots hΔ0).mpr ha')
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun a => Δ.eval (alg a) ≠ 0)
    rw [Finset.card_univ] at this
    have h' : (q : ℝ) = good.card + (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card := by
      exact_mod_cast this.symm
    have h'' : ((univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card : ℝ) ≤ D := by
      exact_mod_cast hbad
    linarith
  have hfib : ∀ a ∈ good, ∃ b : Fin m → AlgebraicClosure F, ∃ πa : Equiv.Perm (Fin m),
      f.map (evalRingHom (alg a)) = ∏ i, (X - C (b i)) ∧ Function.Injective b ∧
      Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c' i * b (π i)) ∧
      Φ.map (evalRingHom (alg a)) = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c' i * b (π i))) ∧
      (∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c' i)) τ).evalEval (alg a)
        (∑ i, c' i * b (π i)) = Δ.eval (alg a) * ∑ i, c' i * b ((π * τ) i)) ∧
      (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c' i * b (π i)) = ∑ i, c' i * b ((πa * π) i) := by
    intro a ha
    obtain ⟨b, hb, hbinj, hu, hΦa, hRa⟩ :=
      exists_fibre_labelling hf hfm c' (Finset.mem_filter.mp ha).2
    obtain ⟨πa, h1, h2⟩ := exists_frobenius_perm fr hfr (hfrφ a) hb hbinj c' hc'
    exact ⟨b, πa, hb, hbinj, hu, hΦa, hRa, h1, h2⟩
  choose! bF πF hbF using hfib
  set u : F → Equiv.Perm (Fin m) → AlgebraicClosure F := fun a π => ∑ i, c' i * bF a (π i)
  set Z : F → (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Prop :=
    fun a Ψ π => Ψ.evalEval (alg a) (u a π) = 0
  have hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).1
  have hsimple : ∀ a ∈ good, ∀ π, ∀ Ψ ∈ 𝒪, Z a Ψ π →
      (derivative Ψ).evalEval (alg a) (u a π) ≠ 0 := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).2
  have hΦmon : Φ.Monic := galoisResolvent_monic _ _
  have hΦdeg : Φ.natDegree = M := by
    obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m (hf.map (evalRingHom (0 : AlgebraicClosure F)))
      (by rw [hf.natDegree_map, hfm])
    have h := (galoisResolvent_spec f (fun i => C (c' i)) (evalRingHom 0) b hb).1
    rw [← hΦmon.natDegree_map (evalRingHom 0)]
    show (Φ.map _).natDegree = M
    rw [h, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, smul_eq_mul, mul_one, M]
  have hΦw : WeightedDegreeLE 1 T Φ := fun j hj => by
    have hjM : j ≤ M := hΦdeg ▸ le_natDegree_of_ne_zero hj
    have := hΦD j
    simp only [T]; omega
  have h𝒪deg : ∀ Ψ ∈ 𝒪, Ψ.natDegree ≤ M ∧ WeightedDegreeLE 1 T Ψ := by
    intro Ψ hΨ
    have hdvd : Ψ ∣ Φ := hprod ▸ Finset.dvd_prod_of_mem _ hΨ
    exact ⟨hΦdeg ▸ natDegree_le_of_dvd hdvd hΦmon.ne_zero,
      WeightedDegreeLE.of_dvd hΦmon.ne_zero hdvd hΦw⟩
  have h𝒪w : ∀ Ψ ∈ 𝒪, WeightedDegreeLE T (T * Ψ.natDegree) Ψ := by
    intro Ψ hΨ j hj
    have hj' : j ≤ Ψ.natDegree := le_natDegree_of_ne_zero hj
    rcases hj'.lt_or_eq with hlt | heq
    · have h1 := (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j
      have : T * j + T ≤ T * Ψ.natDegree := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · subst heq
      rw [(h𝒪 Ψ hΨ).1.coeff_natDegree, natDegree_one, zero_add]
  have hRw : ∀ τ, WeightedDegreeLE T r (resolventPerm f (fun i => C (c' i)) τ) := by
    intro τ j hj
    have hj' : j ≤ D := (le_natDegree_of_ne_zero hj).trans (hRD τ).1
    exact Nat.add_le_add ((hRD τ).2 j) (Nat.mul_le_mul_left T hj')
  have hΔw : WeightedDegreeLE T r (C Δ : (AlgebraicClosure F)[X][Y]) :=
    WeightedDegreeLE.C (hΔD.trans (Nat.le_add_right _ _))
  set G : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → (AlgebraicClosure F)[X][Y] :=
    fun Ψ τ => twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F) Ψ
      (resolventPerm f (fun i => C (c' i)) τ) Δ
  set Fset : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Finset (F × Equiv.Perm (Fin m)) :=
    fun Ψ τ => (good ×ˢ univ).filter fun x => Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ
  have hq' : (q : ℝ) = (p : ℝ) ^ e := by rw [hqe]; push_cast; ring
  have hbound : ∀ Ψ ∈ 𝒪, ∀ τ, ((Fset Ψ τ).card : ℝ) ≤
      (if Ψ ∣ G Ψ τ then 1 else 0) * (q : ℝ) + (Cmax * √(q : ℝ) + B) := by
    intro Ψ hΨ τ
    set Sset := (Fset Ψ τ).image fun x => (alg x.1, u x.1 x.2)
    have hcard : Sset.card = (Fset Ψ τ).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      simp only [Prod.mk.injEq] at hxy
      have h1 : x.1 = y.1 := alg.injective hxy.1
      have hxg : x.1 ∈ good := (Finset.mem_product.mp hx').1
      have h2 : x.2 = y.2 := (hbF x.1 hxg).2.2.1 (by
        have := hxy.2; simp only [u] at this; rw [h1] at this ⊢; exact this)
      exact Prod.ext h1 h2
    have hS' : ∀ P ∈ Sset, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ (resolventPerm f (fun i => C (c' i)) τ).evalEval P.1 P.2 =
          Δ.eval P.1 * fr P.2 := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
      have hxg : x.1 ∈ good := (Finset.mem_product.mp hx1).1
      refine ⟨hx2, hsimple x.1 hxg x.2 Ψ hΨ hx2, hfrφ x.1, (Finset.mem_filter.mp hxg).2, ?_⟩
      simp only [u]
      rw [(hbF x.1 hxg).2.2.2.2.1 τ x.2, (hbF x.1 hxg).2.2.2.2.2.2 x.2, hx3]
    rw [← hcard, hq']
    refine card_le_of_twisted_points p fr hfrx (h𝒪 Ψ hΨ).2 hCmax0 (fun S hS => ?_)
      (fun j => ((h𝒪deg Ψ hΨ).2.coeff_natDegree_le j).trans (by simp only [Dz]; omega))
      ((h𝒪deg Ψ hΨ).1.trans (by simp only [Dz]; omega)) (fun j => ?_) ?_ Sset hS'
      (fun P hP => ?_)
    ·
      by_cases hd : derivative Ψ = 0
      · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun P hP =>
          (hS P hP).2.1 (by rw [hd]; simp)
        rw [hS0, Finset.card_empty, Nat.cast_zero]
        positivity
      · have h := hCf Ψ.natDegree (AlgebraicClosure F) p e he Ψ
          (resolventPerm f (fun i => C (c' i)) τ) (C Δ) (h𝒪 Ψ hΨ).1 (h𝒪 Ψ hΨ).2 hd rfl
          (h𝒪w Ψ hΨ) (hRw τ) hΔw S hS
        have hCle : Cf Ψ.natDegree ≤ Cmax :=
          (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cf j|)
            (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (h𝒪deg Ψ hΨ).1)))
        nlinarith [Real.sqrt_nonneg ((p : ℝ) ^ e)]
    ·
      have hw0 := weightedDegreeLE_zero_twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F)
        (Ψ := Ψ) (R := resolventPerm f (fun i => C (c' i)) τ) (Δ := Δ) (DΨ := T) (DR := D)
        (DΔ := D) (fun j _ => by simpa using (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j)
        (fun j _ => by simpa using (hRD τ).2 j) hΔD
      refine (hw0.coeff_natDegree_le j).trans ?_
      have : Ψ.natDegree * (D + D) ≤ M * (D + D) := Nat.mul_le_mul_right _ (h𝒪deg Ψ hΨ).1
      simp only [Dz]; omega
    · refine (natDegree_twistedComp_le _ _ _ _).trans ?_
      have : Ψ.natDegree * (resolventPerm f (fun i => C (c' i)) τ).natDegree ≤ M * D :=
        Nat.mul_le_mul (h𝒪deg Ψ hΨ).1 (hRD τ).1
      simp only [Dz]; omega
    · obtain ⟨h0, -, h2, -, h4⟩ := hS' P hP
      rw [evalEval_twistedComp _ _ _ _ h2 h4, h0, map_zero, mul_zero]
  have hfix : ∀ a ∈ good, (univ.filter fun i => πF a i = i).card =
      (univ.filter fun y : F => g.evalEval a y = 0).card := by
    intro a ha
    obtain ⟨hb, hbinj, -, -, -, hπ1, -⟩ := hbF a ha
    have hroot : ∀ x, f.evalEval (alg a) x = ∏ i, (x - bF a i) := fun x => by
      rw [← map_evalRingHom_eval, hb, eval_prod]; simp
    have halg : ∀ y : F, f.evalEval (alg a) (alg y) = alg (g.evalEval a y) := fun y =>
      map_mapRingHom_evalEval alg g a y
    have himg : (univ.filter fun i => πF a i = i).image (bF a) =
        (univ.filter fun y : F => g.evalEval a y = 0).image alg := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hfixi : fr (bF a i) = bF a i := by rw [← hπ1, hi]
        obtain ⟨y, hy⟩ := FiniteField.exists_algebraMap_eq_of_pow_card_eq (F := F)
          (x := bF a i) (by
            have h := hfrx (bF a i)
            rw [hfixi, ← hqe] at h
            exact h.symm)
        refine ⟨y, alg.injective ?_, hy⟩
        rw [map_zero, ← halg, hy, hroot]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      · rintro ⟨y, hy, rfl⟩
        have h0 : ∏ i, (alg y - bF a i) = 0 := by rw [← hroot, halg, hy, map_zero]
        obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
        have hi' : alg y = bF a i := sub_eq_zero.mp hi
        refine ⟨i, hbinj ?_, hi'.symm⟩
        rw [hπ1, ← hi', hfrφ]
    rw [← Finset.card_image_of_injective _ hbinj, himg,
      Finset.card_image_of_injective _ alg.injective]
  have hpoints : ∑ a ∈ good, (univ.filter fun y : F => g.evalEval a y = 0).card ≤
      {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
    rw [← Finset.card_sigma]
    have := Finset.card_le_card_of_injOn (fun x : Σ _ : F, F => (x.1, x.2))
      (s := good.sigma fun a => univ.filter fun y : F => g.evalEval a y = 0)
      (t := univ.filter fun P : F × F => g.evalEval P.1 P.2 = 0)
      (fun x hx => by
        obtain ⟨-, h⟩ := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun x _ y _ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2))
    refine this.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp
  have h𝒪card : 𝒪.card ≤ M := by
    calc 𝒪.card = ∑ Ψ ∈ 𝒪, 1 := by simp
      _ ≤ ∑ Ψ ∈ 𝒪, Ψ.natDegree := Finset.sum_le_sum fun Ψ hΨ =>
          (h𝒪 Ψ hΨ).1.natDegree_pos_of_not_isUnit (h𝒪 Ψ hΨ).2.not_isUnit
      _ = Φ.natDegree := by
          rw [← hprod, natDegree_prod_of_monic _ _ fun Ψ hΨ => (h𝒪 Ψ hΨ).1]
      _ = M := hΦdeg
  obtain ⟨hsum1, hsum2⟩ := global_twisted_count good 𝒪 Z hZ πF
  set I := 𝒪 ×ˢ (univ : Finset (Equiv.Perm (Fin m)))
  set sF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((Fset x.1 x.2).card : ℝ)
  set eF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => if x.1 ∣ G x.1 x.2 then 1 else 0
  set fF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((univ.filter fun i => x.2 i = i).card : ℝ)
  have hU : 0 ≤ Cmax * √(q : ℝ) + B := by positivity
  have hs : ∀ x ∈ I, sF x ≤ eF x * q + (Cmax * √(q : ℝ) + B) := fun x hx =>
    hbound x.1 (Finset.mem_product.mp hx).1 x.2
  have hfF : ∀ x ∈ I, 0 ≤ fF x ∧ fF x ≤ m := fun x _ => ⟨by positivity, by
    have := Finset.card_filter_le (univ : Finset (Fin m)) fun i => x.2 i = i
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [fF]
    exact_mod_cast this⟩
  have hsumI : ∑ x ∈ I, sF x = M * good.card := by
    rw [Finset.sum_product]
    simp only [sF]
    exact_mod_cast hsum1
  have heI : ∑ x ∈ I, eF x = M := by
    rw [Finset.sum_product]
    simp only [eF, Finset.sum_boole]
    exact_mod_cast hcnt1
  have hfeI : ∑ x ∈ I, fF x * eF x = M := by
    rw [Finset.sum_product]
    simp only [fF, eF, mul_ite, mul_one, mul_zero]
    simp only [← Finset.sum_filter]
    exact_mod_cast hcnt2
  have hfsI : ∑ x ∈ I, fF x * sF x =
      M * ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) := by
    rw [Finset.sum_product]
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum2
    push_cast at h
    rw [Finset.sum_congr rfl fun a ha => (congrArg (Nat.cast : ℕ → ℝ) (hfix a ha)).symm]
    exact h
  have key := le_of_twisted_counts I sF eF fF hs hfF hsumI hgood heI hfeI hU (by positivity)
    (by positivity) (by positivity)
  rw [hfsI] at key
  have hpts : ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) ≤
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by exact_mod_cast hpoints
  have hIcard : (I.card : ℝ) ≤ M * M := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right _ h𝒪card
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsq1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  exact sub_mul_sqrt_le_of_twisted_counts hMpos (by positivity) hsq1 hCmax0 hB0 (by positivity)
    hIcard key hpts
end Polynomial.Bivariate
end CurveSource14
section CurveSource15
open Polynomial
open scoped Polynomial.Bivariate
universe u
namespace MvPolynomial
open Polynomial.Bivariate
theorem exists_card_zeroSet_ge_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (f : MvPolynomial (Fin 2) F),
      f.totalDegree ≤ d → Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) := by
  choose cm hcm using fun m => Polynomial.Bivariate.exists_card_ge_of_monic.{u} m
  set S : ℝ := ∑ m ∈ Finset.range (d + 1), |cm m|
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => abs_nonneg (cm m)
  refine ⟨S + √(d + 2), fun F _ _ f hfd hirr => ?_⟩
  have hsq := Real.sqrt_nonneg (Fintype.card F : ℝ)
  have hss : √(Fintype.card F : ℝ) * √(Fintype.card F) = Fintype.card F :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rcases le_or_gt (Fintype.card F) (d + 1) with hq | hq
  · have hle : √(Fintype.card F : ℝ) ≤ √(d + 2) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : Fintype.card F ≤ d + 2))
    have : (Fintype.card F : ℝ) ≤ (S + √(d + 2)) * √(Fintype.card F) := by
      nlinarith [mul_le_mul_of_nonneg_right hle hsq]
    exact (sub_nonpos.mpr this).trans (Nat.cast_nonneg _)
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S + √(d + 2) :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun m _ => abs_nonneg (cm m))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hfd))).trans
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_right hcS hsq]
end MvPolynomial
end CurveSource15
section FleetWholePlaneBounds
open Polynomial
open scoped Polynomial.Bivariate
universe u
namespace Polynomial.Bivariate
theorem exists_card_all_frobenius_le_add_mul_sqrt (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ), 0 < e →
      ∀ Ψ : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE 1 m Ψ →
      ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧
        P.1 ^ p ^ e = P.1 ∧ P.2 ^ p ^ e = P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + c * √((p : ℝ) ^ e) := by
  obtain ⟨c, hc⟩ := exists_card_le_add_mul_sqrt.{u} m 1 1
  refine ⟨|c| + 2 * (m : ℝ) ^ 3, by positivity, ?_⟩
  intro K _ _ p _ _ e he Ψ hΨ hirr hder hm hw S hS
  classical
  let good := S.filter fun P => (derivative Ψ).evalEval P.1 P.2 ≠ 0
  let bad := S.filter fun P => ¬ (derivative Ψ).evalEval P.1 P.2 ≠ 0
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hbad : bad.card ≤ 2 * m ^ 3 :=
    card_le_of_evalEval_eq_zero_of_not_dvd hirr hndvd
      (fun j => hw.coeff_natDegree_le j)
      (fun j => hw.derivative.coeff_natDegree_le j)
      hm.le ((natDegree_derivative_lt hdeg).le.trans hm.le)
      bad (fun P hP => ⟨(hS P (Finset.mem_filter.mp hP).1).1,
        by simpa only [not_ne_iff] using (Finset.mem_filter.mp hP).2⟩)
  have hY : WeightedDegreeLE 1 1 (X : K[X][Y]) := by
    simpa using (WeightedDegreeLE.C_mul_X_pow
      (w := 1) (n := 1) (a := (1 : K[X])) (j := 1) (by simp))
  have hgood : (good.card : ℝ) ≤ (p : ℝ) ^ e + c * √((p : ℝ) ^ e) := by
    apply hc K p e he Ψ X 1 hΨ hirr hder hm (by simpa using hw) hY
      (WeightedDegreeLE.one (w := 1) (n := 1)) good
    intro P hP
    obtain ⟨hPS, hd⟩ := Finset.mem_filter.mp hP
    refine ⟨(hS P hPS).1, hd, (hS P hPS).2.1, ?_, ?_⟩
    · simp
    · simpa using (hS P hPS).2.2
  have hsplit : (S.card : ℝ) = (good.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
      (fun P => (derivative Ψ).evalEval P.1 P.2 ≠ 0)).symm
  have hbadR : (bad.card : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by exact_mod_cast hbad
  have hsq : (1 : ℝ) ≤ √((p : ℝ) ^ e) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (Nat.one_le_pow e p (Fact.out : p.Prime).pos)
  have hcmul := mul_le_mul_of_nonneg_right (le_abs_self c)
    (Real.sqrt_nonneg ((p : ℝ) ^ e))
  have hbmul : 2 * (m : ℝ) ^ 3 ≤ 2 * (m : ℝ) ^ 3 * √((p : ℝ) ^ e) := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) ^ 3 by positivity) (sub_nonneg.mpr hsq)]
  rw [hsplit]
  nlinarith
theorem exists_card_le_of_monic (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F] (g : F[X][Y]),
      g.Monic → g.natDegree = m → WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) ≤
        (Fintype.card F : ℝ) + c * √(Fintype.card F) := by
  obtain ⟨c, hc0, hc⟩ := exists_card_all_frobenius_le_add_mul_sqrt.{u} m
  refine ⟨c, hc0, ?_⟩
  intro F _ _ g hg hgm hgw hgd hirr
  classical
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  letI : CharP F p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  let alg := algebraMap F (AlgebraicClosure F)
  letI : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  let f : Polynomial (Polynomial (AlgebraicClosure F)) := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : Function.Injective (mapRingHom alg) := Polynomial.map_injective _ alg.injective
  have hfm : f.natDegree = m := by
    rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfw : WeightedDegreeLE 1 m f := by
    intro j hj
    rw [coeff_map, coe_mapRingHom] at hj ⊢
    have hgj : g.coeff j ≠ 0 := by
      intro hz
      apply hj
      simp [hz]
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hgw j hgj)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff hinjX).mpr hgd
  let T := Finset.univ.filter fun P : F × F => g.evalEval P.1 P.2 = 0
  let embed : F × F → AlgebraicClosure F × AlgebraicClosure F :=
    fun P => (alg P.1, alg P.2)
  have hembed : Function.Injective embed := by
    intro P Q h
    exact Prod.ext (alg.injective (congrArg Prod.fst h))
      (alg.injective (congrArg Prod.snd h))
  let S := T.image embed
  have hScard : S.card = T.card := Finset.card_image_of_injective T hembed
  have hS : ∀ P ∈ S, f.evalEval P.1 P.2 = 0 ∧
      P.1 ^ p ^ (n : ℕ) = P.1 ∧ P.2 ^ p ^ (n : ℕ) = P.2 := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    have hQ0 := (Finset.mem_filter.mp hQ).2
    refine ⟨?_, ?_, ?_⟩
    · change (g.map (mapRingHom alg)).evalEval (alg Q.1) (alg Q.2) = 0
      rw [map_mapRingHom_evalEval, hQ0, map_zero]
    · change (alg Q.1) ^ p ^ (n : ℕ) = alg Q.1
      rw [← map_pow, ← hcard, FiniteField.pow_card]
    · change (alg Q.2) ^ p ^ (n : ℕ) = alg Q.2
      rw [← map_pow, ← hcard, FiniteField.pow_card]
  have h := hc (AlgebraicClosure F) p n n.pos f hf hirr hfd hfm hfw S hS
  have hqR : (p : ℝ) ^ (n : ℕ) = (Fintype.card F : ℝ) := by exact_mod_cast hcard.symm
  rw [hScard, hqR] at h
  have hset : {P : F × F | g.evalEval P.1 P.2 = 0} = (T : Set (F × F)) := by
    ext P
    simp [T]
  simpa only [hset, Set.ncard_coe_finset] using h
end Polynomial.Bivariate
namespace MvPolynomial
open Polynomial.Bivariate
theorem exists_card_zeroSet_le_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F]
      (f : MvPolynomial (Fin 2) F), f.totalDegree ≤ d →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      ({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) ≤
        (Fintype.card F : ℝ) + c * √(Fintype.card F) := by
  choose cm hcm0 hcm using fun m => Polynomial.Bivariate.exists_card_le_of_monic.{u} m
  let S : ℝ := ∑ m ∈ Finset.range (d + 1), cm m
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => hcm0 m
  refine ⟨S + ((d : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro F _ _ f hfd hirr
  have hsq : 0 ≤ √(Fintype.card F : ℝ) := Real.sqrt_nonneg _
  have hsq1 : (1 : ℝ) ≤ √(Fintype.card F : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  rcases le_or_gt (Fintype.card F) (d + 1) with hq | hq
  · have hn : {p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard ≤ (Fintype.card F) ^ 2 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
        Set.ncard_le_card {p : Fin 2 → F | MvPolynomial.eval p f = 0}
    have hnR : ({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) ≤
        (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hn
    have hqd : (Fintype.card F : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      gcongr
      exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    have hb := mul_nonneg (sq_nonneg ((d : ℝ) + 1)) (sub_nonneg.mpr hsq1)
    have hs := mul_nonneg hS hsq
    nlinarith
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S := Finset.single_le_sum
      (fun m _ => hcm0 m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hfd))
    have hmul := mul_le_mul_of_nonneg_right hcS hsq
    have hsquare := mul_nonneg (sq_nonneg ((d : ℝ) + 1)) hsq
    nlinarith
theorem exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F]
      (f : MvPolynomial (Fin 2) F), f.totalDegree ≤ d →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      |({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) - Fintype.card F| ≤
        c * √(Fintype.card F) := by
  obtain ⟨cl, hl⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{u} d
  obtain ⟨cu, hcu0, hu⟩ := exists_card_zeroSet_le_of_absolutelyIrreducible.{u} d
  refine ⟨|cl| + cu, by positivity, ?_⟩
  intro F _ _ f hfd hirr
  have hlo := hl F f hfd hirr
  have hup := hu F f hfd hirr
  have hs := Real.sqrt_nonneg (Fintype.card F : ℝ)
  have hcl : cl ≤ |cl| + cu := (le_abs_self cl).trans (le_add_of_nonneg_right hcu0)
  have hcu : cu ≤ |cl| + cu := by linarith [abs_nonneg cl]
  have hlmul := mul_le_mul_of_nonneg_right hcl hs
  have humul := mul_le_mul_of_nonneg_right hcu hs
  apply abs_le.mpr
  constructor <;> linarith
end MvPolynomial
end FleetWholePlaneBounds
namespace ProfiniteDomain.PointBounds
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
namespace ProfiniteDomain.PointBounds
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
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem card_monic_scaledLineFiber_le
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    Nat.card {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≤
      P.natDegree * Nat.card F := by
  classical
  let ev (t : F) : MvPolynomial (Fin (n + 1)) k →+* F :=
    MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b t)
  let Q (t : F) : Polynomial F := P.map (ev t)
  let T : Finset (F × F) := Finset.univ.filter fun z =>
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
      (scaledLineCoordinates c a b z.1)) z.2 = 0
  have hbound : T.card ≤ (Finset.univ : Finset F).card * P.natDegree := by
    apply Polynomial.Bivariate.card_le_card_mul_of_fibres Finset.univ T Q
    · intro z hz
      refine ⟨Finset.mem_univ _, (hP.map (ev z.1)).ne_zero, ?_⟩
      change (Q z.1).eval z.2 = 0
      simpa only [Q, Polynomial.eval_map] using (Finset.mem_filter.mp hz).2
    · intro t ht
      exact Polynomial.natDegree_map_le
  have hcard : Nat.card {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = T.card := hcard
    _ ≤ (Finset.univ : Finset F).card * P.natDegree := hbound
    _ = P.natDegree * Nat.card F := by
      simp only [Finset.card_univ, Nat.card_eq_fintype_card, Nat.mul_comm]
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped Classical
noncomputable section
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
namespace ProfiniteDomain.PointBounds
open scoped Classical
noncomputable section
theorem monic_hypersurface_relative_error_of_scaled_lines
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      |(Nat.card {z : F × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
            (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
        C * Real.sqrt (Nat.card F)) :
    |(Nat.card {z : (Fin (n + 1) → F) × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤
      C / Real.sqrt (Nat.card F) +
        (P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ)) /
          ((Nat.card F : ℝ) - 1) := by
  let Z (z : (Fin (n + 1) → F) × F) : Prop :=
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0
  let q : ℝ := Nat.card F
  let u : ℝ := Nat.card Fˣ
  let A : ℝ := q ^ n
  let L : ℝ := u ^ n * q ^ n
  let N : ℝ := Nat.card {z : (Fin (n + 1) → F) × F // Z z}
  let Nv (v : ScaledLineParameters F n) : ℝ :=
    Nat.card {z : F × F // Z (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}
  let bad : Finset (ScaledLineParameters F n) :=
    Finset.univ.filter fun v =>
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0
  let d : ℝ := (P.natDegree + 1 : ℕ)
  let bdeg : ℝ := ∑ i, (B.degreeOf i : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hu : 0 < u := by
    dsimp [u]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Fˣ)
  have hA : 0 < A := pow_pos hq _
  have hL : 0 < L := mul_pos (pow_pos hu _) (pow_pos hq _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcard : (Fintype.card (ScaledLineParameters F n) : ℝ) = A * L := by
    rw [← Nat.card_eq_fintype_card]
    simp only [ScaledLineParameters, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    dsimp [A, L, q, u]
    ring
  have hsum : (∑ v, Nv v) = N * L := by
    dsimp [Nv, N, L, u, q]
    exact_mod_cast sum_card_scaledLineFibers Z
  have hbad : (bad.card : ℝ) ≤ (bdeg / (q - 1)) * (A * L) := by
    rw [← hcard]
    apply (div_le_iff₀ (by rw [hcard]; exact mul_pos hA hL)).mp
    simpa only [bad, bdeg, q, Nat.card_eq_fintype_card] using
      scaledParameter_bad_fraction (F := F) B hB
  have good : ∀ v, v ∉ bad → |Nv v - q| ≤ C * Real.sqrt q := by
    intro v hv
    have hvB :
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B ≠ 0 := by
      simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    simpa only [Nv, Z, q] using hgood v.1 v.2.1 v.2.2 hvB
  have all_lines (v : ScaledLineParameters F n) : |Nv v - q| ≤ d * q := by
    have hNv : 0 ≤ Nv v := by dsimp [Nv]; positivity
    have hupper : Nv v ≤ (P.natDegree : ℝ) * q := by
      dsimp [Nv, Z, q]
      exact_mod_cast card_monic_scaledLineFiber_le P hP v.1 v.2.1 v.2.2
    have hmq : 0 ≤ (P.natDegree : ℝ) * q :=
      mul_nonneg (Nat.cast_nonneg _) hq.le
    have hd' : d = (P.natDegree : ℝ) + 1 := by simp only [d, Nat.cast_add, Nat.cast_one]
    rw [hd']
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hbound := sum_error_le_good_bad bad Nv q (C * Real.sqrt q) (d * q)
    (mul_nonneg hC (Real.sqrt_nonneg q)) good (fun v _ => all_lines v)
  rw [hsum, hcard] at hbound
  have hsqrt : C / Real.sqrt q * q = C * Real.sqrt q := by
    calc
      _ = (C / Real.sqrt q) * (Real.sqrt q * Real.sqrt q) := by
        rw [Real.mul_self_sqrt hq.le]
      _ = _ := by
        rw [← mul_assoc, div_mul_cancel₀ C (Real.sqrt_pos.mpr hq).ne']
  have hfinal := relative_error_of_general_incidence N A L q (bad.card : ℝ)
    (C / Real.sqrt q) (bdeg / (q - 1)) d hA hL hq hd hbad
    (by simpa only [hsqrt] using hbound)
  simpa only [N, Z, A, q, d, bdeg, pow_succ, mul_div_assoc] using hfinal
end
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.GenericLine
open Polynomial
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ}
    (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] :=
  Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X
end ProfiniteDomain.GenericLine
namespace ProfiniteDomain.PointBounds
universe u
open Polynomial ProfiniteDomain.GenericLine
open scoped Classical
noncomputable section
def scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) : MvPolynomial (Fin 2) F :=
  Bivariate.equivMvPolynomial F
    (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
      (fun i j => scaledParameterVector (c, a, b) (i, j)))).toRingHom)
theorem eval_scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) (z : Fin 2 → F) :
    MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) =
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b (z 0))) (z 1) := by
  let Λ := genericLinePolynomialCoordinates
    (fun i j => scaledParameterVector (c, a, b) (i, j))
  have hcoeff :
      ((Polynomial.aeval (z 0) : F[X] →ₐ[F] F).restrictScalars k).comp
          (MvPolynomial.aeval Λ) =
        MvPolynomial.aeval (scaledLineCoordinates c a b (z 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Λ, genericLinePolynomialCoordinates, scaledLineCoordinates]
    · simp [Λ, genericLinePolynomialCoordinates, scaledParameterVector, scaledLineCoordinates,
        div_mul_eq_mul_div, add_div]
  have hcoeff' :
      (Polynomial.evalRingHom (z 0)).comp (MvPolynomial.aeval Λ).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b (z 0)) :=
    congrArg AlgHom.toRingHom hcoeff
  rw [scaledLinePlanePolynomial, Bivariate.eval_equivMvPolynomial,
    ← Polynomial.eval₂_evalRingHom, Polynomial.eval₂_map]
  change P.eval₂ ((Polynomial.evalRingHom (z 0)).comp
    (MvPolynomial.aeval Λ).toRingHom) (z 1) = _
  rw [hcoeff']
def scaledLineFiber_equiv_planeZeros
    {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≃
    {z : Fin 2 → F // MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0} where
  toFun z := ⟨![z.1.1, z.1.2], by
    rw [eval_scaledLinePlanePolynomial]
    simpa using z.2⟩
  invFun z := ⟨(z.1 0, z.1 1), by
    rw [← eval_scaledLinePlanePolynomial]
    exact z.2⟩
  left_inv z := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
theorem exists_scaledLineFiber_error_of_absolutelyIrreducible (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k F : Type u) [Field k] [Field F] [Fintype F] [Algebra k F]
        (n : ℕ) (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
        (c : Fin n → Fˣ) (a b : Fin n → F),
        (scaledLinePlanePolynomial P c a b).totalDegree ≤ d →
        Irreducible ((scaledLinePlanePolynomial P c a b).map
          (algebraMap F (AlgebraicClosure F))) →
        |(Nat.card {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
          C * Real.sqrt (Nat.card F) := by
  obtain ⟨C, hC, hbound⟩ :=
    MvPolynomial.exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible d
  refine ⟨C, hC, fun k F _ _ _ _ n P c a b hdeg hirr => ?_⟩
  have hcard :
      Nat.card {z : F × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
          (scaledLineCoordinates c a b z.1)) z.2 = 0} =
      {z : Fin 2 → F | MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0}.ncard := by
    rw [Nat.card_congr (scaledLineFiber_equiv_planeZeros P c a b),
      Nat.card_eq_fintype_card]
    exact Set.fintypeCard_eq_ncard
      {z : Fin 2 → F | MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0}
  rw [hcard, Nat.card_eq_fintype_card]
  exact hbound F (scaledLinePlanePolynomial P c a b) hdeg hirr
end
end ProfiniteDomain.PointBounds
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
section PortModule14
section
universe u v w x y
namespace MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
private lemma exists_nonzero_constant_mem
    (A K L τ : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L] [Finite τ]
    (I : Ideal (MvPolynomial τ A))
    (h : ∀ x : τ → L, ¬ ∀ p ∈ I,
      eval₂Hom ((algebraMap K L).comp (algebraMap A K)) x p = 0) :
    ∃ f : A, f ≠ 0 ∧ C f ∈ I := by
  classical
  let J := I.map (algebraMap (MvPolynomial τ A) (MvPolynomial τ K))
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hm
    apply h x
    intro p hp
    have hp' := hJm (Ideal.mem_map_of_mem
      (algebraMap (MvPolynomial τ A) (MvPolynomial τ K)) hp)
    rw [hx, mem_vanishingIdeal_singleton_iff] at hp'
    simpa only [MvPolynomial.algebraMap_def, aeval_eq_eval₂Hom, eval₂Hom_map_hom] using hp'
  have h1 : algebraMap (MvPolynomial τ A) (MvPolynomial τ K) 1 ∈ J := by simp [hJ]
  obtain ⟨m, hm, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors A).map (C (σ := τ))) (MvPolynomial τ K) I 1).mp h1
  obtain ⟨f, hf, rfl⟩ := hm
  exact ⟨f, mem_nonZeroDivisors_iff_ne_zero.mp hf, by simpa using hmI⟩
private lemma exists_nonzero_coeff_of_not_isUnit
    {R ι : Type*} [Field R] {p : MvPolynomial ι R}
    (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    ∃ d : ι →₀ ℕ, d ≠ 0 ∧ p.coeff d ≠ 0 := by
  classical
  by_contra! h
  have he : p = C (p.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    · simp [coeff_C_of_ne_zero hd, h d hd]
  apply hu
  rw [he]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro hc
  apply hp
  rw [he, hc, map_zero]
private lemma not_isUnit_of_coeff_ne_zero
    {R ι : Type*} [CommRing R] [IsReduced R]
    {p : MvPolynomial ι R} {d : ι →₀ ℕ}
    (hd : d ≠ 0) (hc : p.coeff d ≠ 0) : ¬ IsUnit p := by
  intro hu
  obtain ⟨a, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact hc (coeff_C_of_ne_zero hd a)
private lemma support_subset_Iic_of_totalDegree_le
    {R ι : Type*} [CommSemiring R] [Finite ι] [DecidableEq ι]
    (p : MvPolynomial ι R) {N : ℕ} (hp : p.totalDegree ≤ N) :
    p.support ⊆ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => N) := by
  intro d hd
  rw [Finset.mem_Iic]
  exact fun i => (le_degreeOf_of_mem_support i hd).trans
    ((degreeOf_le_totalDegree p i).trans hp)
private noncomputable def genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) :
    MvPolynomial ι (MvPolynomial (β × s) R) :=
  ∑ d : s, monomial d.val (X (i, d))
private lemma coeff_genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) (d : s) :
    (genericPolynomial R s i).coeff d.val = X (i, d) := by
  classical
  simp [genericPolynomial, coeff_sum, coeff_monomial]
private lemma map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S)
    (x : β × s → S) :
    (genericPolynomial R s i).map (eval₂Hom φ x) =
      ∑ d : s, monomial d.val (x (i, d)) := by
  classical
  simp [genericPolynomial, map_sum, map_monomial]
private lemma sum_monomial_subtype_coeff
    {R ι : Type*} [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (p : MvPolynomial ι R) (hp : p.support ⊆ s) :
    ∑ d : s, monomial d.val (p.coeff d.val) = p := by
  classical
  calc
    _ = ∑ d ∈ s, monomial d (p.coeff d) :=
      (Finset.sum_subtype s (fun _ => Iff.rfl) (fun d => monomial d (p.coeff d))).symm
    _ = ∑ d ∈ p.support, monomial d (p.coeff d) := by
      symm
      apply Finset.sum_subset hp
      intro d _ hd
      simp [notMem_support_iff.mp hd]
    _ = p := support_sum_monomial_coeff p
private lemma map_genericPolynomial_eq
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S) (x : β × s → S)
    (p : MvPolynomial ι S) (hp : p.support ⊆ s) (hx : ∀ d : s, x (i, d) = p.coeff d.val) :
    (genericPolynomial R s i).map (eval₂Hom φ x) = p := by
  rw [map_genericPolynomial]
  simpa [hx] using sum_monomial_subtype_coeff s p hp
private noncomputable def nonconstantCertificate
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i j : β) :
    MvPolynomial (β × s) R := by
  classical
  exact ∑ d : s, if d.val = 0 then 0 else X (j, d) * X (i, d)
private lemma not_isUnit_map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommRing S] [IsReduced S] [Nontrivial S]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S)
    (h : eval₂Hom φ x (nonconstantCertificate R s i j) = 1) :
    ¬ IsUnit ((genericPolynomial R s i).map (eval₂Hom φ x)) := by
  classical
  intro hu
  obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hx (d : s) (hd : d.val ≠ 0) : x (i, d) = 0 := by
    have he := congrArg (coeff d.val) ha
    simpa [coeff_map, coeff_genericPolynomial, coeff_C_of_ne_zero hd] using he
  have hz : eval₂Hom φ x (nonconstantCertificate R s i j) = 0 := by
    unfold nonconstantCertificate
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d.val = 0
    · simp [hd]
    · simp [hd, hx d hd]
  exact zero_ne_one (hz.symm.trans h)
private lemma eval_nonconstantCertificate
    {R S ι β : Type*} [CommSemiring R] [Field S] [DecidableEq ι]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S) (d : s) (hd : d.val ≠ 0)
    (hc : x (i, d) ≠ 0)
    (hx : ∀ e : s, x (j, e) = if e = d then (x (i, d))⁻¹ else 0) :
    eval₂Hom φ x (nonconstantCertificate R s i j) = 1 := by
  classical
  simp only [nonconstantCertificate, map_sum, apply_ite, map_zero, map_mul,
    eval₂Hom_X', hx]
  rw [Finset.sum_eq_single d]
  · simp [hd, hc]
  · intro e _ he
    simp [he]
  · simp
private noncomputable def factorizationIdeal
    {A ι : Type*} [CommRing A] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ)) :
    Ideal (MvPolynomial (Fin 4 × s) A) :=
  Ideal.span (Set.range (fun d =>
      (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).coeff d) ∪
    {nonconstantCertificate A s (0 : Fin 4) 2 - 1, nonconstantCertificate A s (1 : Fin 4) 3 - 1})
private lemma not_forall_eval_factorizationIdeal
    {A L ι : Type*} [CommRing A] [Field L] (P : MvPolynomial ι A) (c : A →+* L)
    (hP : Irreducible (P.map c)) (s : Finset (ι →₀ ℕ)) (x : Fin 4 × s → L) :
    ¬ ∀ p ∈ factorizationIdeal P s, eval₂Hom c x p = 0 := by
  intro hx
  let F := eval₂Hom c x
  have hFC : F.comp C = c := by ext a; simp [F]
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    exact hx _ (Ideal.subset_span (Or.inl ⟨d, rfl⟩))
  have hfac : P.map c =
      (genericPolynomial A s (0 : Fin 4)).map F * (genericPolynomial A s 1).map F := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_map, hFC] using hE
  have hone (p : MvPolynomial (Fin 4 × s) A) (hp : p - 1 ∈ factorizationIdeal P s) : F p = 1 := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_one] using hx _ hp
  have hU := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert _ _)))
  have hV := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl)))
  rcases hP.isUnit_or_isUnit hfac with hQ | hR
  · exact not_isUnit_map_genericPolynomial s 0 2 c x hU hQ
  · exact not_isUnit_map_genericPolynomial s 1 3 c x hV hR
private lemma exists_factorizationIdeal_le_ker
    {A S ι : Type*} [CommRing A] [Field S] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ))
    (φ : A →+* S) {q r : MvPolynomial ι S} (hqs : q.support ⊆ s) (hrs : r.support ⊆ s)
    (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hq : ¬ IsUnit q) (hr : ¬ IsUnit r) (hqr : P.map φ = q * r) :
    ∃ x, factorizationIdeal P s ≤ RingHom.ker (eval₂Hom φ x) := by
  classical
  obtain ⟨d, hd, hqd⟩ := exists_nonzero_coeff_of_not_isUnit hq0 hq
  obtain ⟨e, he, hre⟩ := exists_nonzero_coeff_of_not_isUnit hr0 hr
  let d' : s := ⟨d, hqs (mem_support_iff.mpr hqd)⟩
  let e' : s := ⟨e, hrs (mem_support_iff.mpr hre)⟩
  let x : Fin 4 × s → S := fun z =>
    if z.1 = 0 then q.coeff z.2.val else
    if z.1 = 1 then r.coeff z.2.val else
    if z.1 = 2 then (if z.2 = d' then (q.coeff d)⁻¹ else 0) else
      (if z.2 = e' then (r.coeff e)⁻¹ else 0)
  let F := eval₂Hom φ x
  have hFC : F.comp C = φ := by ext a; simp [F]
  have hQ : (genericPolynomial A s (0 : Fin 4)).map F = q :=
    map_genericPolynomial_eq s 0 φ x q hqs fun _ => by simp [x]
  have hR : (genericPolynomial A s (1 : Fin 4)).map F = r :=
    map_genericPolynomial_eq s 1 φ x r hrs fun _ => by simp [x]
  have hU : F (nonconstantCertificate A s (0 : Fin 4) 2) = 1 := by
    apply eval_nonconstantCertificate s 0 2 φ x d' hd
    · simpa [x, d'] using hqd
    · exact fun a => by simp [x, d']
  have hV : F (nonconstantCertificate A s (1 : Fin 4) 3) = 1 := by
    apply eval_nonconstantCertificate s 1 3 φ x e' he
    · simpa [x, e'] using hre
    · exact fun a => by simp [x, e']
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    simp only [map_sub, map_mul, map_map, hFC, hQ, hR, hqr, sub_self]
  refine ⟨x, ?_⟩
  unfold factorizationIdeal
  apply Ideal.span_le.mpr
  rintro a (⟨d, rfl⟩ | rfl | rfl)
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, coeff_map, coeff_zero] using
      congrArg (coeff d) hE
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hU
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hV
private lemma exists_nonzero_no_bounded_factorization
    (A K L ι : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L]
    (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K L).comp (algebraMap A K))))
    (s : Finset (ι →₀ ℕ)) :
    ∃ f : A, f ≠ 0 ∧ ∀ (S : Type*) [Field S] (φ : A →+* S), φ f ≠ 0 →
      ∀ q r : MvPolynomial ι S, q.support ⊆ s → r.support ⊆ s →
        q ≠ 0 → r ≠ 0 → P.map φ = q * r → IsUnit q ∨ IsUnit r := by
  obtain ⟨f, hf, hfI⟩ := exists_nonzero_constant_mem A K L (Fin 4 × s) (factorizationIdeal P s)
    (not_forall_eval_factorizationIdeal P _ hP s)
  refine ⟨f, hf, fun S _ φ hφ q r hqs hrs hq0 hr0 hqr => ?_⟩
  by_contra! hu
  obtain ⟨x, hx⟩ := exists_factorizationIdeal_le_ker P s φ hqs hrs hq0 hr0 hu.1 hu.2 hqr
  exact hφ (by simpa only [RingHom.mem_ker, eval₂Hom_C] using hx hfI)
theorem exists_away_irreducible_map
    (A : Type u) [CommRing A] [IsDomain A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    (ι : Type x) [Finite ι] (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K Kbar).comp (algebraMap A K)))) :
    ∃ f : A, f ≠ 0 ∧
      ∀ (κ : Type y) [Field κ] (φ : Localization.Away f →+* κ),
        Irreducible (P.map (φ.comp (algebraMap A (Localization.Away f)))) := by
  classical
  obtain ⟨d, hd, hPd⟩ := exists_nonzero_coeff_of_not_isUnit hP.ne_zero hP.not_isUnit
  have hPdA : P.coeff d ≠ 0 := fun h => hPd (by simp [coeff_map, h])
  let s := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => P.totalDegree)
  obtain ⟨f, hf, hspecialize⟩ :=
    exists_nonzero_no_bounded_factorization A K Kbar ι P hP s
  refine ⟨f * P.coeff d, mul_ne_zero hf hPdA, fun κ _ φ => ?_⟩
  let ψ := φ.comp (algebraMap A (Localization.Away (f * P.coeff d)))
  have hψ : ψ (f * P.coeff d) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * P.coeff d))
      (f * P.coeff d)).map φ).ne_zero
  rw [map_mul] at hψ
  obtain ⟨hψf, hψd⟩ := mul_ne_zero_iff.mp hψ
  have hcoeff : (P.map ψ).coeff d ≠ 0 := by simpa only [coeff_map] using hψd
  have hzero : P.map ψ ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  refine ⟨not_isUnit_of_coeff_ne_zero hd hcoeff, fun q r hqr => ?_⟩
  obtain ⟨hq, hr⟩ := mul_ne_zero_iff.mp (hqr ▸ hzero : q * r ≠ 0)
  have hdegree : q.totalDegree + r.totalDegree ≤ P.totalDegree := by
    rw [← totalDegree_mul_of_isDomain hq hr, ← hqr]
    exact Finset.sup_mono (support_map_subset ψ P)
  exact hspecialize κ ψ hψf q r
    (support_subset_Iic_of_totalDegree_le q (by omega))
    (support_subset_Iic_of_totalDegree_le r (by omega)) hq hr hqr
end MvPolynomial
end
end PortModule14
namespace ProfiniteDomain.GenericLine
open Polynomial
universe w
theorem map_planePolynomial {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (p : A[X][X]) :
    (Bivariate.equivMvPolynomial A p).map ψ =
      Bivariate.equivMvPolynomial B (p.map (mapRingHom ψ)) := by
  have h : (MvPolynomial.map ψ).comp (Bivariate.equivMvPolynomial A).toRingEquiv.toRingHom =
      (Bivariate.equivMvPolynomial B).toRingEquiv.toRingHom.comp
        (mapRingHom (mapRingHom ψ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    · simp
  exact RingHom.congr_fun h p
theorem totalDegree_map_le {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (ψ : A →+* B) (p : MvPolynomial σ A) :
    (p.map ψ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset ψ p)
theorem genericLinePolynomialCoordinates_scaled
    {E : Type*} [Field E] {n : ℕ} (p : Fin n → Fin 3 → E)
    (hp : ∀ i, p i 0 ≠ 0) (i : Fin n) :
    C (p i 0) * genericLinePolynomialCoordinates p i.succ =
      C (p i 2) + C (p i 1) * X := by
  have ha : p i 0 * (p i 2 / p i 0) = p i 2 := by
    field_simp [hp i]
  have hb : p i 0 * (p i 1 / p i 0) = p i 1 := by
    field_simp [hp i]
  simp only [genericLinePolynomialCoordinates, Fin.cons_succ, mul_add, ← mul_assoc,
    ← C_mul, ha, hb]
theorem exists_away_genericLine_absolutelyIrreducible
    {k D E : Type*} [Field k] [CommRing D] [IsDomain D] [Algebra k D]
    [Field E] [Algebra k E] [Algebra D E] [IsScalarTower k D E] [IsFractionRing D E]
    {n : ℕ} (p : Fin n → Fin 3 → D) (hp : ∀ i, p i 0 ≠ 0)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (habs : Irreducible
      ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j)))).toRingHom)).map
            (algebraMap E (AlgebraicClosure E)))) :
    ∃ B : D, B ≠ 0 ∧ ∃ d : ℕ,
      ∀ (F : Type w) [Field F] [Algebra k F] (φ : D →ₐ[k] F),
        φ B ≠ 0 → (∀ i, φ (p i 0) ≠ 0) →
          let R := Bivariate.equivMvPolynomial F
            (P.map (MvPolynomial.aeval
              (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom)
          R.totalDegree ≤ d ∧
            Irreducible (R.map (algebraMap F (AlgebraicClosure F))) := by
  classical
  let Λ := genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j))
  let Z : Finset E := Finset.univ.biUnion fun i => (Λ i).coeffs
  obtain ⟨⟨Δ, hΔ⟩, hZ⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D) Z
  have hΔ0 : Δ ≠ 0 := nonZeroDivisors.ne_zero hΔ
  have hΔE : algebraMap D E Δ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hΔ
  let S := Localization.Away Δ
  letI : Algebra S E :=
    (IsLocalization.Away.lift Δ (isUnit_iff_ne_zero.mpr hΔE)).toAlgebra
  haveI : IsScalarTower D S E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hΔE) a).symm
  have hpow : Submonoid.powers Δ ≤ nonZeroDivisors D :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hΔ0
  haveI : IsFractionRing S E :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers Δ) S E hpow
  haveI : IsDomain S := IsLocalization.isDomain_localization hpow
  have hinj : Function.Injective (algebraMap S E) := IsFractionRing.injective S E
  have hZS : ∀ a ∈ Z, a ∈ Set.range (algebraMap S E) := by
    intro a ha
    obtain ⟨r, hr⟩ := hZ a ha
    refine ⟨IsLocalization.mk' S r
      (⟨Δ, 1, pow_one Δ⟩ : Submonoid.powers Δ), ?_⟩
    show IsLocalization.lift _ _ = a
    rw [IsLocalization.lift_mk'_spec, hr, Algebra.smul_def]
  have hΛS : ∀ i, ∃ q : Polynomial S, q.map (algebraMap S E) = Λ i := by
    intro i
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun m => ?_)
    by_cases hm : (Λ i).coeff m = 0
    · rw [hm]
      exact ⟨0, map_zero _⟩
    · exact hZS _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, coeff_mem_coeffs hm⟩)
  choose ΛS hΛS using hΛS
  haveI : IsScalarTower k S E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k D S, ← IsScalarTower.algebraMap_apply D S E,
      ← IsScalarTower.algebraMap_apply k D E]
  let lamS : MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial S := MvPolynomial.aeval ΛS
  have hlam :
      (mapRingHom (algebraMap S E)).comp lamS.toRingHom =
        (MvPolynomial.aeval Λ).toRingHom := by
    have h : (Polynomial.mapAlgHom (IsScalarTower.toAlgHom k S E)).comp lamS =
        MvPolynomial.aeval Λ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [lamS, hΛS]
    exact congrArg AlgHom.toRingHom h
  let RS := Bivariate.equivMvPolynomial S (P.map lamS.toRingHom)
  have hRS : RS.map (algebraMap S E) =
      Bivariate.equivMvPolynomial E (P.map (MvPolynomial.aeval Λ).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, Polynomial.map_map, hlam]
  have hΛzero : ΛS 0 = X := by
    apply Polynomial.map_injective (algebraMap S E) hinj
    rw [hΛS]
    simp [Λ, genericLinePolynomialCoordinates]
  have hΛscaled (i : Fin n) :
      C (algebraMap D S (p i 0)) * ΛS i.succ =
        C (algebraMap D S (p i 2)) + C (algebraMap D S (p i 1)) * X := by
    apply Polynomial.map_injective (algebraMap S E) hinj
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      hΛS, ← IsScalarTower.algebraMap_apply D S E]
    have hpE (j : Fin n) : algebraMap D E (p j 0) ≠ 0 := by
      intro h
      exact hp j ((IsFractionRing.injective D E) (h.trans (map_zero _).symm))
    exact genericLinePolynomialCoordinates_scaled (E := E) (n := n)
      (fun i j => algebraMap D E (p i j)) hpE i
  obtain ⟨f, hf0, hf⟩ := MvPolynomial.exists_away_irreducible_map.{_, _, _, _, w}
    S E (AlgebraicClosure E) (Fin 2) RS (by
      rwa [← MvPolynomial.map_map, hRS])
  obtain ⟨⟨f₀, sf⟩, hf₀⟩ := IsLocalization.mk'_surjective (Submonoid.powers Δ) f
  change IsLocalization.mk' S f₀ sf = f at hf₀
  have hf₀0 : f₀ ≠ 0 := by
    intro h
    subst f₀
    simp only [IsLocalization.mk'_zero] at hf₀
    exact hf0 hf₀.symm
  refine ⟨Δ * f₀, mul_ne_zero hΔ0 hf₀0, RS.totalDegree, fun F _ _ φ hφ hden => ?_⟩
  obtain ⟨hφΔ, hφf⟩ := mul_ne_zero_iff.mp (show φ Δ * φ f₀ ≠ 0 by rwa [← map_mul])
  let φS : S →ₐ[k] F :=
    IsLocalization.Away.liftAlgHom Δ (f := φ) (isUnit_iff_ne_zero.mpr hφΔ)
  have hφS (a : D) : φS (algebraMap D S a) = φ a := by
    exact IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hφΔ) a
  have hφSf : φS f ≠ 0 := by
    intro h
    have hh : φ f₀ = φ sf * φS (IsLocalization.mk' S f₀ sf) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
    rw [hf₀, h, mul_zero] at hh
    exact hφf hh
  have hΛF : ∀ i, (ΛS i).map φS.toRingHom =
      genericLinePolynomialCoordinates (fun i j => φ (p i j)) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hΛzero]
      simp [genericLinePolynomialCoordinates]
    · apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (hden j))
      have hh := congrArg (Polynomial.map φS.toRingHom) (hΛscaled j)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X] at hh
      change C (φS (algebraMap D S (p j 0))) * (ΛS j.succ).map φS.toRingHom =
        C (φS (algebraMap D S (p j 2))) + C (φS (algebraMap D S (p j 1))) * X at hh
      simp only [hφS] at hh
      rw [hh]
      exact (genericLinePolynomialCoordinates_scaled (E := F) (n := n)
        (fun i j => φ (p i j)) hden j).symm
  have hlamF :
      (mapRingHom φS.toRingHom).comp lamS.toRingHom =
        (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom := by
    have h : (Polynomial.mapAlgHom φS).comp lamS =
        MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, lamS, MvPolynomial.aeval_X,
        Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe] using hΛF i
    exact congrArg AlgHom.toRingHom h
  have hRF : RS.map φS.toRingHom =
      Bivariate.equivMvPolynomial F
        (P.map (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, Polynomial.map_map, hlamF]
  refine ⟨by rw [← hRF]; exact totalDegree_map_le _ _, ?_⟩
  have hunit : IsUnit ((algebraMap F (AlgebraicClosure F)).comp φS.toRingHom f) :=
    isUnit_iff_ne_zero.mpr (by simpa using hφSf)
  have hi := hf (AlgebraicClosure F) (IsLocalization.Away.lift f hunit)
  rw [IsLocalization.Away.lift_comp, ← MvPolynomial.map_map, hRF] at hi
  exact hi
end ProfiniteDomain.GenericLine
namespace ProfiniteDomain.PointBounds
theorem exists_nat_threshold_sqrt_error (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, M ≤ q →
      C / Real.sqrt (q : ℝ) + D / ((q : ℝ) - 1) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)))
  refine ⟨M, fun q hMq => ?_⟩
  have hlarge : max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) < (q : ℝ) :=
    hM.trans_le (by exact_mod_cast hMq)
  have hq2 : 2 < (q : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hx : (2 * C / ε) ^ 2 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_left _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hy : 2 * D / ε + 1 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_right _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hcdiv : 0 ≤ 2 * C / ε := by positivity
  have hs : 2 * C / ε ≤ Real.sqrt (q : ℝ) := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (q : ℝ)]
  have hfirst : C / Real.sqrt (q : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hsqrt).mpr
    have hmul := (div_le_iff₀ hε).mp hs
    nlinarith
  have hsecond : D / ((q : ℝ) - 1) ≤ ε / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
    have hdiv : 2 * D / ε ≤ (q : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀ hε).mp hdiv
    nlinarith
  linarith
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped Classical
theorem exists_monic_hypersurface_relative_error_threshold
    {k : Type*} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type*) [Field F] [Fintype F] [Algebra k F],
      M ≤ Nat.card F →
      (∀ (c : Fin n → Fˣ) (a b : Fin n → F),
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
        |(Nat.card {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
          C * Real.sqrt (Nat.card F)) →
      |(Nat.card {z : (Fin (n + 1) → F) × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
            (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_threshold_sqrt_error C
    ((P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ))) hC (by positivity) hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hcard hgood
  exact (monic_hypersurface_relative_error_of_scaled_lines P hP B hB C hC hgood).trans
    (hM (Nat.card F) hcard)
end ProfiniteDomain.PointBounds
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace ProfiniteDomain.PointBounds
open Polynomial
variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
variable {ι : Type*}
theorem hypersurface_hom_relation (P : Polynomial (MvPolynomial ι k))
    (φ : AdjoinRoot P →ₐ[k] F) :
    Polynomial.eval₂
      (MvPolynomial.eval₂Hom (algebraMap k F)
        (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))))
      (φ (AdjoinRoot.root P)) P = 0 := by
  have hcoeff :
      (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))) :
        MvPolynomial ι k →ₐ[k] F) =
      φ.comp (AdjoinRoot.ofAlgHom k P) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  change Polynomial.eval₂
    (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i)))).toRingHom
    (φ (AdjoinRoot.root P)) P = 0
  rw [hcoeff]
  change Polynomial.eval₂ (φ.toRingHom.comp (AdjoinRoot.of P))
    (φ (AdjoinRoot.root P)) P = 0
  exact (Polynomial.hom_eval₂ P (AdjoinRoot.of P) φ.toRingHom
    (AdjoinRoot.root P)).symm.trans (by rw [AdjoinRoot.eval₂_root, map_zero])
noncomputable def hypersurface_hom_equiv_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    (AdjoinRoot P →ₐ[k] F) ≃
      {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} where
  toFun φ := ⟨((fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))),
    φ (AdjoinRoot.root P)), hypersurface_hom_relation P φ⟩
  invFun xy := AdjoinRoot.liftAlgHom P (MvPolynomial.aeval xy.1.1) xy.1.2 xy.2
  left_inv φ := by
    apply AdjoinRoot.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) (C (MvPolynomial.X i)) =
          φ (AdjoinRoot.of P (MvPolynomial.X i))
      simp
    · change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) X = φ (AdjoinRoot.root P)
      rw [Polynomial.eval₂_X]
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom
        xy.1.2 (C (MvPolynomial.X i)) = xy.1.1 i
      simp
    · change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom xy.1.2 X = xy.1.2
      rw [Polynomial.eval₂_X]
theorem card_hypersurface_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card (AdjoinRoot P →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  Nat.card_congr (hypersurface_hom_equiv_zeroSet P)
theorem card_hypersurface_quotient_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card ((Polynomial (MvPolynomial ι k) ⧸ Ideal.span {P}) →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  card_hypersurface_hom_eq_zeroSet P
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open Polynomial ProfiniteDomain.GenericLine
universe u
noncomputable section
theorem exists_monic_quotient_point_threshold_of_good_lines
    {k : Type u} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0) (d : ℕ)
    (hsections : ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F]
      (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      (scaledLinePlanePolynomial P c a b).totalDegree ≤ d ∧
      Irreducible ((scaledLinePlanePolynomial P c a b).map
        (algebraMap F (AlgebraicClosure F))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨C, hC, hcurve⟩ := exists_scaledLineFiber_error_of_absolutelyIrreducible.{u} d
  obtain ⟨M, hM⟩ := exists_monic_hypersurface_relative_error_threshold
    P hP B hB C hC hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hq
  rw [card_hypersurface_quotient_hom_eq_zeroSet]
  apply hM F hq
  intro c a b hgood
  obtain ⟨hdeg, hirr⟩ := hsections F c a b hgood
  exact hcurve k F n P c a b hdeg hirr
theorem exists_monic_quotient_point_threshold_of_generic_plane
    {k E : Type u} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  classical
  let D := MvPolynomial (Fin n × Fin 3) k
  let ev : D →ₐ[k] E := MvPolynomial.aeval fun q => p q.1 q.2
  letI : Algebra D E := ev.toRingHom.toAlgebra
  haveI : IsScalarTower k D E := IsScalarTower.of_algebraMap_eq fun c => (ev.commutes c).symm
  let e : FractionRing D ≃ₐ[k] E :=
    (hind.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans IntermediateField.topEquiv
  let eD : FractionRing D ≃ₐ[D] E :=
    { e.toRingEquiv with
      commutes' := fun a => hind.aevalEquivField_algebraMap_apply_coe a }
  haveI : IsFractionRing D E := IsFractionRing.of_algEquiv eD
  let Xp : Fin n → Fin 3 → D := fun i j => MvPolynomial.X (i, j)
  have hmap (i : Fin n) (j : Fin 3) : algebraMap D E (Xp i j) = p i j := by
    change ev (MvPolynomial.X (i, j)) = _
    exact MvPolynomial.aeval_X (fun q : Fin n × Fin 3 => p q.1 q.2) (i, j)
  have hgeneric : (fun i j => algebraMap D E (Xp i j)) = p :=
    funext fun i => funext (hmap i)
  obtain ⟨B, hB, d, hspecial⟩ :=
    exists_away_genericLine_absolutelyIrreducible (E := E) Xp
      (fun i => MvPolynomial.X_ne_zero (i, 0)) P (by rwa [hgeneric])
  refine exists_monic_quotient_point_threshold_of_good_lines P hP B hB d ?_ hε
  intro F _ _ _ c a b hgood
  let v := scaledParameterVector (c, a, b)
  let φ : D →ₐ[k] F := MvPolynomial.aeval v
  have hφ (i : Fin n) (j : Fin 3) : φ (Xp i j) = v (i, j) := by
    exact MvPolynomial.aeval_X v (i, j)
  have hden (i : Fin n) : φ (Xp i 0) ≠ 0 := by
    rw [hφ]
    simpa [v, scaledParameterVector] using (c i).ne_zero
  have hs := hspecial F φ hgood hden
  simpa only [hφ, scaledLinePlanePolynomial, v] using hs
end
end ProfiniteDomain.PointBounds

end
section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
section PortModule0
section
universe u
section
open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct
abbrev Algebra.IsGeometricallyIrreducible (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIrreducible (Spec.map (ofHom (algebraMap k S)))
theorem Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIrreducible k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'],
        IrreducibleSpace (PrimeSpectrum (S ⊗[k] k')) := by
  rw [Algebra.IsGeometricallyIrreducible, geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => ?_
  exact ⟨fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K) (h ..),
    fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K).symm (h ..)⟩
end
end
end PortModule0
section PortModule1
section
open scoped TensorProduct
theorem finite_separableClosure_kernel_aux_domain
    (k : Type*) [Field k] (ι : Type*) (k' : Type*) [Field k'] [Algebra k k'] :
    IsDomain (TensorProduct k k' (FractionRing (MvPolynomial ι k))) := by
  let P := MvPolynomial ι k
  let B := FractionRing P
  let S := TensorProduct k P k'
  have hSdom : IsDomain S := by
    have e2 : TensorProduct k k' P ≃ₐ[k'] MvPolynomial ι k' := MvPolynomial.algebraTensorAlgEquiv k
        k'
    have : IsDomain (TensorProduct k k' P) := e2.toMulEquiv.isDomain (MvPolynomial ι k')
    have e1 : TensorProduct k P k' ≃ₐ[k] TensorProduct k k' P := Algebra.TensorProduct.comm k _ _
    exact e1.toMulEquiv.isDomain (TensorProduct k k' P)
  have hinj : Function.Injective (algebraMap P S) := FaithfulSMul.algebraMap_injective P S
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors P)) (TensorProduct P
      S B) :=
    IsLocalization.tensor B (nonZeroDivisors P)
  have hsub : Algebra.algebraMapSubmonoid S (nonZeroDivisors P) ≤ nonZeroDivisors S := by
    rintro x ⟨p, hp, rfl⟩
    have hp' : p ≠ 0 := by simpa [mem_nonZeroDivisors_iff_ne_zero] using hp
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hh => hp' (hinj (by rw [hh]; simp))
  have hdom2 : IsDomain (TensorProduct P S B) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (TensorProduct P S B) hsub
  have ec : TensorProduct P B S ≃ₐ[B] TensorProduct k B k' :=
    Algebra.TensorProduct.cancelBaseChange k P B B k'
  have e0 : TensorProduct P S B ≃ₐ[P] TensorProduct P B S := Algebra.TensorProduct.comm P _ _
  have d1 : IsDomain (TensorProduct P B S) := e0.symm.toMulEquiv.isDomain (TensorProduct P S B)
  have d2 : IsDomain (TensorProduct k B k') := ec.symm.toMulEquiv.isDomain (TensorProduct P B S)
  have e2 : TensorProduct k B k' ≃ₐ[k] TensorProduct k k' B := Algebra.TensorProduct.comm k _ _
  exact e2.symm.toMulEquiv.isDomain (TensorProduct k B k')
theorem finite_separableClosure_kernel (k K : Type*) [Field k] [Field K] [Algebra k K]
    (s : Finset K) (htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)))
    (hfin : Module.Finite ↥(IntermediateField.adjoin k (s : Set K))
      ↥(separableClosure (↥(IntermediateField.adjoin k (s : Set K))) K)) :
    Module.Finite k ↥(separableClosure k K) := by
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀def
  set k' := separableClosure k K with hk'def
  set E := separableClosure (↥F₀) K with hEdef
  have hstep1 : k' ≤ IntermediateField.restrictScalars k E :=
    separableClosure.le_restrictScalars k (↥F₀) K
  have halg : Algebra.IsAlgebraic k ↥k' := separableClosure.isAlgebraic k K
  have hld : k'.LinearDisjoint (↥F₀) := by
    have hai : AlgebraicIndependent k (fun x : (s : Set K) => (x : K)) := htb.left
    have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
    have hadj : IntermediateField.adjoin k (Set.range (fun x : (s : Set K) => (x : K))) = F₀ := by
      rw [hF₀def, hr]
    have efield : FractionRing (MvPolynomial (s : Set K) k) ≃ₐ[k] ↥F₀ :=
      hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)
    have hdomFr : IsDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k))) :=
      finite_separableClosure_kernel_aux_domain k (s : Set K) ↥k'
    have tcongr : TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k)) ≃ₐ[k]
        TensorProduct k ↥k' ↥F₀ :=
      Algebra.TensorProduct.congr (AlgEquiv.refl) efield
    have hdomF₀ : IsDomain (TensorProduct k ↥k' ↥F₀) :=
      tcongr.symm.toMulEquiv.isDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K)
          k)))
    have hisField : IsField (TensorProduct k ↥k' ↥F₀) :=
      Algebra.TensorProduct.isField_of_isAlgebraic k ↥k' ↥F₀ (Or.inl halg)
    exact IntermediateField.LinearDisjoint.of_isField hisField
  have hrank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) = Module.rank k
      ↥k' :=
    hld.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hle : IntermediateField.adjoin (↥F₀) (↑k' : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => hstep1 hx
  have : Module.Finite (↥F₀) ↥E := hfin
  have hle_rank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) ≤ Module.rank
      (↥F₀) ↥E :=
    LinearMap.rank_le_of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hE_fin : Module.rank (↥F₀) ↥E < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr
      inferInstance
  have hkk'_fin : Module.rank k ↥k' < Cardinal.aleph0 := by
    rw [← hrank]
    exact hle_rank.trans_lt hE_fin
  exact Module.rank_lt_aleph0_iff.mp hkk'_fin
theorem essFiniteType_separableClosure (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    Algebra.EssFiniteType k (separableClosure k K) := by
  obtain ⟨s, hs⟩ :=
      IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure k K
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀
  have htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)) := hs.left
  have h1 : Algebra.IsAlgebraic
      (↥(Algebra.adjoin k (Set.range (fun x : (s : Set K) => (x : K))))) K := htb.isAlgebraic
  have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
  rw [hr] at h1
  have halg : Algebra.IsAlgebraic F₀ K := by
    constructor; intro x; rw [IntermediateField.isAlgebraic_adjoin_iff]; exact h1.isAlgebraic x
  have hEFT : Algebra.EssFiniteType F₀ K :=
    Algebra.EssFiniteType.of_comp k F₀ K
  have hfin : Module.Finite F₀ K :=
    @Algebra.finite_of_essFiniteType_of_isAlgebraic _ _ _ _ _ hEFT halg
  have hMfin : Module.Finite F₀ ↥(separableClosure F₀ K) := by
    have : FiniteDimensional F₀ K := hfin
    exact Module.Finite.of_injective
      (IsScalarTower.toAlgHom F₀ (separableClosure F₀ K) K).toLinearMap Subtype.val_injective
  have hkfin : Module.Finite k ↥(separableClosure k K) :=
    finite_separableClosure_kernel k K s htb hMfin
  infer_instance
theorem part2 (k K : Type*) [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) :
    Module.Finite k (separableClosure k K) := by
  rw [IntermediateField.fg_top_iff] at hfg
  have hef : Algebra.EssFiniteType k (separableClosure k K) :=
    essFiniteType_separableClosure k K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem directedUnion_subdomain_isDomain
    (R : Type*) [CommRing R] [Nontrivial R]
    (S : Set (Subalgebra ℕ R))
    (hdir : DirectedOn (· ≤ ·) S)
    (hcover : ∀ x : R, ∃ A ∈ S, x ∈ A)
    (hdom : ∀ A ∈ S, IsDomain A) :
    NoZeroDivisors R := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨A₁, hA₁, haA₁⟩ := hcover a
  obtain ⟨A₂, hA₂, hbA₂⟩ := hcover b
  obtain ⟨A, hA, hA₁A, hA₂A⟩ := hdir A₁ hA₁ A₂ hA₂
  have haA : a ∈ A := hA₁A haA₁
  have hbA : b ∈ A := hA₂A hbA₂
  have := hdom A hA
  set a' : ↥A := ⟨a, haA⟩ with ha'
  set b' : ↥A := ⟨b, hbA⟩ with hb'
  have hab' : a' * b' = 0 := by
    apply Subtype.ext
    push_cast
    simpa using hab
  rcases mul_eq_zero.mp hab' with h | h
  · left
    have : (a' : R) = 0 := by rw [h]; rfl
    simpa [ha'] using this
  · right
    have : (b' : R) = 0 := by rw [h]; rfl
    simpa [hb'] using this
private theorem coeff_isSeparable_of_factor
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (f : Polynomial K) (hfm : f.Monic) (hfd : f ∣ (minpoly F α).map (algebraMap F K))
    (hsα : (minpoly F α).Separable) (hα0 : minpoly F α ≠ 0) (n : ℕ) :
    IsSeparable F (f.coeff n) := by
  set Ω := AlgebraicClosure K
  set fΩ := f.map (algebraMap K Ω) with hfΩ
  have hfΩmonic : fΩ.Monic := hfm.map _
  have hsplit : fΩ.Splits := IsAlgClosed.splits fΩ
  have hpΩ : (minpoly F α).map (algebraMap F Ω)
      = ((minpoly F α).map (algebraMap F K)).map (algebraMap K Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F K Ω]
  have hpΩne : (minpoly F α).map (algebraMap F Ω) ≠ 0 := by
    rw [hpΩ]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K Ω)).mpr
      ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective F K)).mpr hα0)
  have hfΩdvd : fΩ ∣ (minpoly F α).map (algebraMap F Ω) := by
    rw [hpΩ, hfΩ]; exact Polynomial.map_dvd _ hfd
  have hroots_mem : ∀ r ∈ fΩ.roots, r ∈ Set.range (algebraMap (separableClosure F Ω) Ω) := by
    intro r hr
    have hrp : r ∈ ((minpoly F α).map (algebraMap F Ω)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpΩne hfΩdvd) hr
    rw [Polynomial.mem_roots hpΩne] at hrp
    have hev : (minpoly F α).map (algebraMap F Ω) |>.IsRoot r := hrp
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hev
    have hsepr : IsSeparable F r := hsα.of_dvd (minpoly.dvd F r hev)
    exact ⟨⟨r, mem_separableClosure_iff.mpr hsepr⟩, rfl⟩
  have hlift : fΩ ∈ Polynomial.lifts (algebraMap (separableClosure F Ω) Ω) := by
    rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit hfΩmonic]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, hs⟩ := hroots_mem r hr
    rw [Polynomial.mem_lifts]
    refine ⟨(Polynomial.X : Polynomial (separableClosure F Ω)) - Polynomial.C s, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hs]
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts fΩ).mp hlift n
  have hcfΩ : fΩ.coeff n = algebraMap K Ω (f.coeff n) := by rw [hfΩ, Polynomial.coeff_map]
  have hcsep : IsSeparable F (fΩ.coeff n) := by
    rw [← hc]
    have hcs : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
    have hmap : minpoly F (algebraMap (separableClosure F Ω) Ω c) = minpoly F c :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective _ _) c
    unfold IsSeparable at hcs ⊢
    rwa [hmap]
  rw [hcfΩ] at hcsep
  have hmap2 : minpoly F (algebraMap K Ω (f.coeff n)) = minpoly F (f.coeff n) :=
    minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective K Ω) (f.coeff n)
  unfold IsSeparable at hcsep ⊢
  rwa [hmap2] at hcsep
theorem tensorSep_minpoly_irreducible (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (hα : IsIntegral F α) (hsα : (minpoly F α).Separable) :
    Irreducible ((minpoly F α).map (algebraMap F K)) := by
  set p := minpoly F α with hp
  have hpm : p.Monic := minpoly.monic hα
  have hpne : p ≠ 0 := hpm.ne_zero
  have hirr : Irreducible p := minpoly.irreducible hα
  have hpdeg : 0 < p.natDegree := hirr.natDegree_pos
  set pK := p.map (algebraMap F K) with hpK
  have hpKm : pK.Monic := hpm.map _
  have hpKdeg : pK.natDegree = p.natDegree := by rw [hpK]; exact hpm.natDegree_map _
  have hinjFK : Function.Injective (algebraMap F K) := FaithfulSMul.algebraMap_injective F K
  rw [Polynomial.Monic.irreducible_iff_natDegree hpKm]
  refine ⟨?_, ?_⟩
  · intro h1
    have : pK.natDegree = 0 := by rw [h1]; simp
    rw [hpKdeg] at this
    omega
  · intro g h hgm hhm hgh
    have hgdvd : g ∣ pK := ⟨h, hgh.symm⟩
    have hglift : g ∈ Polynomial.lifts (algebraMap F K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have hsep : IsSeparable F (g.coeff n) :=
        coeff_isSeparable_of_factor F K α g hgm (by rw [← hpK]; exact hgdvd)
          (by rw [← hp]; exact hsα) (by rw [← hp]; exact hpne) n
      have hmem : g.coeff n ∈ separableClosure F K := mem_separableClosure_iff.mpr hsep
      rw [hsc] at hmem
      exact IntermediateField.mem_bot.mp hmem
    obtain ⟨g₀, hg₀map, hg₀deg, hg₀mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hglift hgm
    have hg₀dvd : g₀ ∣ p := by
      rw [← Polynomial.map_dvd_map (algebraMap F K) hinjFK hg₀mon, hg₀map, ← hpK]
      exact hgdvd
    obtain ⟨e, he⟩ := hg₀dvd
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · left
      have hz : g₀.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · right
      have hez : e.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpdeg2 : p.natDegree = g₀.natDegree + e.natDegree := by
        rw [he]; exact Polynomial.natDegree_mul (hg₀mon.ne_zero)
          (by rintro rfl; simp only [mul_zero] at he; exact hpne (by rw [he]))
      have hghdeg : pK.natDegree = g.natDegree + h.natDegree := by
        rw [← hgh]; exact hgm.natDegree_mul hhm
      omega
open Polynomial in
theorem tensorSep_finite_isField (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] :
    IsField (K ⊗[F] L) := by
  have hsep : Algebra.IsSeparable F L := IntermediateField.isSeparable_tower_bot F L
  set pb : PowerBasis F L := Field.powerBasisOfFiniteOfSeparable F L with hpb
  set p : F[X] := minpoly F pb.gen with hp
  set pK : K[X] := p.map (algebraMap F K) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F pb.gen)
  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible F K hsc pb.gen (IsIntegral.of_finite F pb.gen)
      (Algebra.IsSeparable.isSeparable F pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional K (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite
  have hroot : (aeval (AdjoinRoot.root pK) (minpoly F pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← Polynomial.aeval_map_algebraMap K, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : L →ₐ[F] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg
  set φ := Algebra.TensorProduct.lift (Algebra.ofId K (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : K) ⊗ₜ[F] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, Algebra.TensorProduct.lift_tmul]; simp [hg, PowerBasis.lift_gen]
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨(1 : K) ⊗ₜ[F] pb.gen, hφgen⟩
  have hdimL : Module.finrank F L = p.natDegree := by
    rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank K (K ⊗[F] L) = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank K (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F K)]
  have hdimeq : Module.finrank K (K ⊗[F] L) = Module.finrank K (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj
  let e : (K ⊗[F] L) ≃ₐ[K] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot pK)) e.toMulEquiv
private theorem map_id_injective_of_injective (F K : Type*) [Field F] [Field K] [Algebra F K]
    {A B : Type*} [Field A] [Field B] [Algebra F A] [Algebra F B] (ι : A →ₐ[F] B)
    (hι : Function.Injective ι) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) ι) :=
  Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := K) ι.toLinearMap hι
set_option synthInstance.maxHeartbeats 40000 in
theorem geomIrred_tensor_sep_isDomain (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) :
    IsDomain (K ⊗[F] (SeparableClosure F)) := by
  set R := K ⊗[F] (SeparableClosure F) with hR
  let φ : (L : IntermediateField F (SeparableClosure F)) → (K ⊗[F] L →ₐ[K] R) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id K K) L.val
  have hφinj : ∀ (L : IntermediateField F (SeparableClosure F)), Function.Injective (φ L) :=
    fun L => map_id_injective_of_injective F K L.val L.val.injective
  have hmono : ∀ (L₁ L₂ : IntermediateField F (SeparableClosure F)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id K K) (L₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  let S : Set (Subalgebra ℕ R) :=
    { A | ∃ L : IntermediateField F (SeparableClosure F),
        FiniteDimensional F L ∧ A = ((φ L).range).restrictScalars ℕ }
  have hcov : ∀ x : R, ∃ L : IntermediateField F (SeparableClosure F),
      FiniteDimensional F L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul k s =>
        refine ⟨IntermediateField.adjoin F {s}, ?_, ?_⟩
        · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
        · refine ⟨k ⊗ₜ[F] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin F {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id K K) _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨L₁, hL₁, haL₁⟩ := ha
        obtain ⟨L₂, hL₂, hbL₂⟩ := hb
        refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
          (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)
  have hnzd : NoZeroDivisors R := by
    refine directedUnion_subdomain_isDomain R S ?_ ?_ ?_
    ·
      rintro A₁ ⟨L₁, hL₁, rfl⟩ A₂ ⟨L₂, hL₂, rfl⟩
      refine ⟨((φ (L₁ ⊔ L₂)).range).restrictScalars ℕ,
        ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, rfl⟩, ?_, ?_⟩
      · exact fun x hx => hmono L₁ (L₁ ⊔ L₂) le_sup_left hx
      · exact fun x hx => hmono L₂ (L₁ ⊔ L₂) le_sup_right hx
    ·
      intro x
      obtain ⟨L, hL, hxL⟩ := hcov x
      exact ⟨((φ L).range).restrictScalars ℕ, ⟨L, hL, rfl⟩, hxL⟩
    ·
      rintro A ⟨L, hL, rfl⟩
      have hfield : IsField (K ⊗[F] L) := tensorSep_finite_isField F K hsc L
      let : Field (K ⊗[F] L) := hfield.toField
      have : IsDomain (K ⊗[F] L) := Field.isDomain
      let e : (K ⊗[F] L) ≃ₐ[K] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
      have : IsDomain ((φ L).range) := e.symm.toMulEquiv.isDomain (K ⊗[F] L)
      exact (inferInstance : IsDomain ((φ L).range))
  exact NoZeroDivisors.to_isDomain R
end
end PortModule1
section PortModule2
section
open scoped TensorProduct
private theorem flat_algebraMap_mem_nonZeroDivisors
    (B : Type*) [CommRing B] [IsDomain B] (R : Type*) [CommRing R] [Algebra B R]
    [Module.Flat B R] (p : B) (hp : p ∈ nonZeroDivisors B) :
    (algebraMap B R) p ∈ nonZeroDivisors R := by
  have hBinj : Function.Injective (LinearMap.lsmul B B p) := by
    intro a b hab
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hab
    exact mul_left_cancel₀ (nonZeroDivisors.ne_zero hp) hab
  have hT := Module.Flat.lTensor_preserves_injective_linearMap (M := R)
    (LinearMap.lsmul B B p) hBinj
  have hcomm : (TensorProduct.rid B R).toLinearMap.comp
      (LinearMap.lTensor R (LinearMap.lsmul B B p))
      = (LinearMap.lsmul B R p).comp (TensorProduct.rid B R).toLinearMap := by
    ext r
    simp [LinearMap.lsmul_apply, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have hRinj : Function.Injective (LinearMap.lsmul B R p) := by
    have h1 : Function.Injective ((TensorProduct.rid B R).toLinearMap.comp
        (LinearMap.lTensor R (LinearMap.lsmul B B p))) :=
      (TensorProduct.rid B R).injective.comp hT
    rw [hcomm] at h1
    intro a b hab
    obtain ⟨a', rfl⟩ := (TensorProduct.rid B R).surjective a
    obtain ⟨b', rfl⟩ := (TensorProduct.rid B R).surjective b
    exact congrArg _ (h1 hab)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · apply hRinj
    simp only [LinearMap.lsmul_apply, map_zero]
    rw [Algebra.smul_def]; exact hy
  · apply hRinj
    simp only [LinearMap.lsmul_apply, map_zero]
    rw [Algebra.smul_def, mul_comm]; exact hy
private theorem comap_nilradical_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : (nilradical S).comap f = nilradical R := by
  rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.comap_bot_of_injective f hf]
  rfl
theorem tensor_irreducible_of_fractionRing
    (Ls : Type*) [Field Ls] (B : Type*) [CommRing B] [IsDomain B] [Algebra Ls B]
    (L : Type*) [Field L] [Algebra Ls L]
    (hE : IrreducibleSpace (PrimeSpectrum ((FractionRing B) ⊗[Ls] L))) :
    IrreducibleSpace (PrimeSpectrum (B ⊗[Ls] L)) := by
  set R := B ⊗[Ls] L with hR
  set E := FractionRing B with hEdef
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors B))
      (TensorProduct B R E) := IsLocalization.tensor E (nonZeroDivisors B)
  have hsub : Algebra.algebraMapSubmonoid R (nonZeroDivisors B) ≤ nonZeroDivisors R := by
    rintro x ⟨p, hp, rfl⟩
    exact flat_algebraMap_mem_nonZeroDivisors B R p hp
  have hlocinj : Function.Injective (algebraMap R (TensorProduct B R E)) :=
    IsLocalization.injective (TensorProduct B R E) hsub
  have eRE : TensorProduct B R E ≃ₐ[B] E ⊗[Ls] L :=
    (Algebra.TensorProduct.comm B R E).trans
      ((Algebra.TensorProduct.cancelBaseChange Ls B E E L).restrictScalars B)
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at hE ⊢
  have hET : (nilradical (TensorProduct B R E)).IsPrime := by
    rw [← comap_nilradical_of_injective (eRE : TensorProduct B R E →+* E ⊗[Ls] L) eRE.injective]
    exact hE.comap (eRE : TensorProduct B R E →+* E ⊗[Ls] L)
  rw [← comap_nilradical_of_injective _ hlocinj]
  exact hET.comap (algebraMap R (TensorProduct B R E))
theorem tensorField_irreducible_descent_of_algClosure
    (Ls : Type*) [Field Ls] (E : Type*) [Field E] [Algebra Ls E]
    (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [Algebra E Ebar]
    [IsScalarTower Ls E Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hEbar : IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L))) :
    IrreducibleSpace (PrimeSpectrum (E ⊗[Ls] L)) := by
  set R0 := E ⊗[Ls] L with hR0
  let eqv : (TensorProduct E R0 Ebar) ≃+* (Ebar ⊗[Ls] L) :=
    (Algebra.TensorProduct.comm E R0 Ebar).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange Ls E Ebar Ebar L).toRingEquiv
  have hT : IrreducibleSpace (PrimeSpectrum (TensorProduct E R0 Ebar)) := by
    let H : PrimeSpectrum (TensorProduct E R0 Ebar) ≃ₜ PrimeSpectrum (Ebar ⊗[Ls] L) :=
    { toFun := PrimeSpectrum.comap eqv.symm.toRingHom
      invFun := PrimeSpectrum.comap eqv.toRingHom
      left_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
      right_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
      continuous_toFun := PrimeSpectrum.continuous_comap _
      continuous_invFun := PrimeSpectrum.continuous_comap _ }
    exact H.irreducibleSpace_iff.mpr hEbar
  have hsurj := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := R0) (B := TensorProduct E R0 Ebar)
  exact Function.Surjective.irreducibleSpace
      (PrimeSpectrum.continuous_comap _) hsurj
theorem irreducibleSpace_baseChange_purelyInseparable
    (Ls' : Type*) [Field Ls'] (B' : Type*) [CommRing B'] [IsDomain B'] [Algebra Ls' B']
    (L : Type*) [Field L] [Algebra Ls' L] [IsPurelyInseparable Ls' L] :
    IrreducibleSpace (PrimeSpectrum (B' ⊗[Ls'] L)) := by
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  set R := B' ⊗[Ls'] L with hR
  have : Nontrivial R := by infer_instance
  obtain ⟨q, hq⟩ := ExpChar.exists Ls'
  have hqne : q ≠ 0 := (expChar_pos Ls' q).ne'
  have hinjLs : Function.Injective (algebraMap Ls' R) := (algebraMap Ls' R).injective
  have : ExpChar R q := expChar_of_injective_ringHom hinjLs q
  set φ : B' →+* R := Algebra.TensorProduct.includeLeftRingHom with hφ
  have hφinj : Function.Injective φ := by
    have hL : Function.Injective (algebraMap Ls' L) := (algebraMap Ls' L).injective
    exact Algebra.TensorProduct.includeLeft_injective (S := Ls') hL
  have hext : ∀ (z : R) (m : ℕ), z ^ (q ^ m) ∈ φ.range →
      ∀ N, m ≤ N → z ^ (q ^ N) ∈ φ.range := by
    intro z m hm N hN
    have hzz : z ^ (q ^ N) = (z ^ (q ^ m)) ^ (q ^ (N - m)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN]
    rw [hzz]; exact Subring.pow_mem _ hm _
  have key : ∀ z : R, ∃ n : ℕ, z ^ (q ^ n) ∈ φ.range := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b x =>
        obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls' q x
        refine ⟨n, ?_⟩
        have hpt : (b ⊗ₜ[Ls'] x : R) ^ (q ^ n) = φ (c • b ^ (q ^ n)) := by
          rw [Algebra.TensorProduct.tmul_pow, ← hc, hφ]
          show _ = Algebra.TensorProduct.includeLeftRingHom (c • b ^ (q ^ n))
          rw [Algebra.TensorProduct.includeLeftRingHom_apply,
            Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
        rw [hpt]; exact ⟨_, rfl⟩
    | add z w hz hw =>
        obtain ⟨nz, hnz⟩ := hz
        obtain ⟨nw, hnw⟩ := hw
        refine ⟨max nz nw, ?_⟩
        have hadd : (z + w) ^ (q ^ (max nz nw))
            = z ^ (q ^ (max nz nw)) + w ^ (q ^ (max nz nw)) := by
          have := (iterateFrobenius R q (max nz nw)).map_add z w
          simpa [iterateFrobenius_def] using this
        rw [hadd]
        exact Subring.add_mem _ (hext z nz hnz _ (le_max_left _ _))
          (hext w nw hnw _ (le_max_right _ _))
  constructor
  · rw [Ideal.ne_top_iff_one, mem_nilradical]
    rintro ⟨k, hk⟩
    simp at hk
  · intro x y hxy
    rw [mem_nilradical] at hxy
    obtain ⟨nx, ax, hax⟩ := key x
    obtain ⟨ny, ay, hay⟩ := key y
    set N := max nx ny with hN
    have hxN : x ^ (q ^ N) ∈ φ.range := hext x nx ⟨ax, hax⟩ N (le_max_left _ _)
    have hyN : y ^ (q ^ N) ∈ φ.range := hext y ny ⟨ay, hay⟩ N (le_max_right _ _)
    obtain ⟨a, ha⟩ := hxN
    obtain ⟨b, hb⟩ := hyN
    have hqNne : q ^ N ≠ 0 := pow_ne_zero _ hqne
    have heq : (x * y) ^ (q ^ N) = φ (a * b) := by
      rw [mul_pow, ← ha, ← hb, map_mul]
    have hprodnil : IsNilpotent ((x * y) ^ (q ^ N)) := by
      obtain ⟨k, hk⟩ := hxy
      refine ⟨k, ?_⟩
      rw [← pow_mul, mul_comm (q ^ N) k, pow_mul, hk, zero_pow hqNne]
    rw [heq] at hprodnil
    have habnil : IsNilpotent (a * b) := by
      obtain ⟨k, hk⟩ := hprodnil
      exact ⟨k, hφinj (by rwa [map_pow, map_zero])⟩
    have hab0 : a * b = 0 := IsReduced.eq_zero _ habnil
    rcases mul_eq_zero.mp hab0 with h0 | h0
    · left
      rw [mem_nilradical]
      exact ⟨q ^ N, by rw [← ha, h0, map_zero]⟩
    · right
      rw [mem_nilradical]
      exact ⟨q ^ N, by rw [← hb, h0, map_zero]⟩
set_option synthInstance.maxHeartbeats 40000 in
theorem perfectBase_algClosure_tensor_isField
    (P : Type*) [Field P] [PerfectField P]
    (Ω : Type*) [Field Ω] [Algebra P Ω] [IsAlgClosed Ω]
    [Algebra.IsSeparable P Ω] [Algebra.IsAlgebraic P Ω]
    (L' : Type*) [Field L'] [Algebra P L']
    (hsc : separableClosure P L' = ⊥) :
    IsField (Ω ⊗[P] L') := by
  have : IsSepClosure P Ω := ⟨IsSepClosed.of_isAlgClosed Ω, inferInstance⟩
  let eΩ : Ω ≃ₐ[P] (SeparableClosure P) := IsSepClosure.equiv P Ω (SeparableClosure P)
  let e1 : (Ω ⊗[P] L') ≃ₐ[P] ((SeparableClosure P) ⊗[P] L') :=
    Algebra.TensorProduct.congr eΩ (AlgEquiv.refl)
  let e2 : ((SeparableClosure P) ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) :=
    Algebra.TensorProduct.comm P (SeparableClosure P) L'
  let e : (Ω ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) := e1.trans e2
  suffices h : IsField (L' ⊗[P] (SeparableClosure P)) by
    exact MulEquiv.isField h e.toMulEquiv
  set R := L' ⊗[P] (SeparableClosure P) with hR
  have : IsDomain R := geomIrred_tensor_sep_isDomain P L' hsc
  let φ : (L : IntermediateField P (SeparableClosure P)) → (L' ⊗[P] L →ₐ[L'] R) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id L' L') L.val
  have hφinj : ∀ (L : IntermediateField P (SeparableClosure P)), Function.Injective (φ L) := by
    intro L
    have key : (φ L).toLinearMap = LinearMap.lTensor L' (L.val.toLinearMap) := by
      apply TensorProduct.ext'
      intro x y
      show (φ L) (x ⊗ₜ[P] y) = LinearMap.lTensor L' (L.val.toLinearMap) (x ⊗ₜ[P] y)
      rw [LinearMap.lTensor_tmul]
      show Algebra.TensorProduct.map (AlgHom.id L' L') L.val (x ⊗ₜ[P] y) = _
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    rw [show ⇑(φ L) = ⇑(LinearMap.lTensor L' (L.val.toLinearMap)) from by rw [← key]; rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ L.val.injective
  have hmono : ∀ (L₁ L₂ : IntermediateField P (SeparableClosure P)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id L' L') (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id L' L') (L₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  have hcov : ∀ x : R, ∃ L : IntermediateField P (SeparableClosure P),
      FiniteDimensional P L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul k s =>
        refine ⟨IntermediateField.adjoin P {s}, ?_, ?_⟩
        · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
        · refine ⟨k ⊗ₜ[P] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin P {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id L' L') _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨L₁, hL₁, haL₁⟩ := ha
        obtain ⟨L₂, hL₂, hbL₂⟩ := hb
        refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
          (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)
  refine ⟨exists_pair_ne R, fun x y => mul_comm x y, ?_⟩
  intro a ha
  obtain ⟨L, hL, haL⟩ := hcov a
  have : FiniteDimensional P L := hL
  have hfield : IsField (L' ⊗[P] L) := tensorSep_finite_isField P L' hsc L
  let : Field (L' ⊗[P] L) := hfield.toField
  have : IsDomain (L' ⊗[P] L) := Field.isDomain
  let e : (L' ⊗[P] L) ≃ₐ[L'] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
  have hrangeField : IsField ((φ L).range) := MulEquiv.isField hfield e.symm.toMulEquiv
  set a' : (φ L).range := ⟨a, haL⟩ with ha'
  have ha'0 : a' ≠ 0 := by
    intro h
    apply ha
    have : (a' : R) = 0 := by rw [h]; rfl
    simpa [ha'] using this
  obtain ⟨c, hc⟩ := hrangeField.mul_inv_cancel ha'0
  refine ⟨(c : R), ?_⟩
  have : ((a' * c : (φ L).range) : R) = ((1 : (φ L).range) : R) := by rw [hc]
  rw [Subalgebra.coe_mul, Subalgebra.coe_one] at this
  simpa [ha'] using this
theorem algClosure_tensor_fg
    (P : Type*) [Field P]
    (Ω : Type*) [Field Ω] [Algebra P Ω]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hF : IsField (Ω ⊗[P] L')) :
    letI : Field (Ω ⊗[P] L') := hF.toField
    (⊤ : IntermediateField Ω (Ω ⊗[P] L')).FG := by
  let : Field (Ω ⊗[P] L') := hF.toField
  classical
  rw [IntermediateField.fg_def] at hfg
  obtain ⟨S, hSfin, hSadj⟩ := hfg
  refine ⟨hSfin.toFinset.image (Algebra.TensorProduct.includeRight : L' →ₐ[P] _), ?_⟩
  rw [Finset.coe_image, Set.Finite.coe_toFinset]
  set K : IntermediateField Ω (Ω ⊗[P] L') :=
    IntermediateField.adjoin Ω (Algebra.TensorProduct.includeRight '' S) with hK
  have hmem : ∀ b : L', (Algebra.TensorProduct.includeRight b : Ω ⊗[P] L') ∈ K := by
    have hsub : S ⊆ ((K.restrictScalars P).comap
        (Algebra.TensorProduct.includeRight)) := by
      intro s hs
      show Algebra.TensorProduct.includeRight s ∈ K
      exact IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
    have hle : IntermediateField.adjoin P S ≤
        (K.restrictScalars P).comap (Algebra.TensorProduct.includeRight) :=
      IntermediateField.adjoin_le_iff.mpr hsub
    rw [hSadj] at hle
    intro b
    exact hle (by trivial)
  have hpure : ∀ x : Ω ⊗[P] L', x ∈ {t | ∃ a b, a ⊗ₜ[P] b = t} →
      x ∈ (K.toSubalgebra.restrictScalars P) := by
    rintro x ⟨a, b, rfl⟩
    have hx : a ⊗ₜ[P] b
        = algebraMap Ω (Ω ⊗[P] L') a * Algebra.TensorProduct.includeRight b := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]; simp
    show a ⊗ₜ[P] b ∈ K.toSubalgebra
    rw [hx]
    exact mul_mem (K.algebraMap_mem a) (hmem b)
  rw [eq_top_iff]
  rintro x -
  have hxsub : x ∈ K.toSubalgebra.restrictScalars P := by
    have htop : Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} = ⊤ :=
      Algebra.TensorProduct.adjoin_tmul_eq_top P Ω L'
    have hsub2 : Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t}
        ≤ K.toSubalgebra.restrictScalars P :=
      Algebra.adjoin_le hpure
    have hx : x ∈ Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} := by
      rw [htop]; trivial
    exact hsub2 hx
  exact hxsub
open Polynomial in
theorem tensorSep_finite_isField'
    (K₀ : Type*) [Field K₀] (M : Type*) [Field M] [Algebra K₀ M]
    (hsc : separableClosure K₀ M = ⊥)
    (F' : Type*) [Field F'] [Algebra K₀ F'] [Algebra.IsSeparable K₀ F'] [FiniteDimensional K₀ F'] :
    IsField (M ⊗[K₀] F') := by
  set pb : PowerBasis K₀ F' := Field.powerBasisOfFiniteOfSeparable K₀ F' with hpb
  set p : K₀[X] := minpoly K₀ pb.gen with hp
  set pK : M[X] := p.map (algebraMap K₀ M) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite K₀ pb.gen)
  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible K₀ M hsc pb.gen (IsIntegral.of_finite K₀ pb.gen)
      (Algebra.IsSeparable.isSeparable K₀ pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional M (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite
  have hroot : (aeval (AdjoinRoot.root pK) (minpoly K₀ pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← Polynomial.aeval_map_algebraMap M, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : F' →ₐ[K₀] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg
  set φ := Algebra.TensorProduct.lift (Algebra.ofId M (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : M) ⊗ₜ[K₀] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, Algebra.TensorProduct.lift_tmul]; simp [hg, PowerBasis.lift_gen]
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨(1 : M) ⊗ₜ[K₀] pb.gen, hφgen⟩
  have hdimL : Module.finrank K₀ F' = p.natDegree := by rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank M (M ⊗[K₀] F') = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank M (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K₀ M)]
  have hdimeq : Module.finrank M (M ⊗[K₀] F') = Module.finrank M (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj
  let ee : (M ⊗[K₀] F') ≃ₐ[M] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot pK)) ee.toMulEquiv
end
end PortModule2
section PortModule3
section
open scoped TensorProduct
theorem algClosedBase_omega_alg_closed_in_Ebar
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (β : Ebar) (hβ : IsIntegral Ω β) :
    β ∈ Set.range (algebraMap Ω Ebar) := by
  have hirr : Irreducible (minpoly Ω β) := minpoly.irreducible hβ
  have hdeg : (minpoly Ω β).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible Ω hirr
  exact minpoly.mem_range_of_degree_eq_one Ω β hdeg
theorem algClosedBase_mvpoly_eq_zero_of_vanish
    (Ω : Type*) [Field Ω] [Infinite Ω] (ι : Type*) (a g : MvPolynomial ι Ω)
    (ha : a ≠ 0)
    (hvanish : ∀ x : ι → Ω, MvPolynomial.eval x a ≠ 0 → MvPolynomial.eval x g = 0) :
    g = 0 := by
  have hag : a * g = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x a = 0
    · rw [hx, zero_mul]
    · rw [hvanish x hx, mul_zero]
  rcases mul_eq_zero.mp hag with h | h
  · exact absurd h ha
  · exact h
open MvPolynomial in
noncomputable def algClosedBase_myPhi (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) :
    (Ebar ⊗[Ω] MvPolynomial ι Ω) →ₐ[Ω] Ebar :=
  (Algebra.TensorProduct.rid Ω Ω Ebar).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (MvPolynomial.aeval lam))
open MvPolynomial in
theorem algClosedBase_myPhi_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) (a : Ebar) (h : MvPolynomial ι Ω) :
    algClosedBase_myPhi Ω Ebar ι lam (a ⊗ₜ[Ω] h)
      = a * algebraMap Ω Ebar (MvPolynomial.aeval lam h) := by
  show (Algebra.TensorProduct.rid Ω Ω Ebar)
    (Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (MvPolynomial.aeval lam) (a ⊗ₜ[Ω] h)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul,
    Algebra.smul_def, mul_comm]
noncomputable def algClosedBase_jK (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    MvPolynomial ι Ω →ₐ[Ω] K₀ :=
  e.toAlgHom.comp
    (IsScalarTower.toAlgHom Ω (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)))
theorem algClosedBase_jK_apply (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (c : MvPolynomial ι Ω) :
    algClosedBase_jK Ω K₀ ι e c
      = e (algebraMap (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)) c) := rfl
theorem algClosedBase_clear_one (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (k : K₀) :
    ∃ (a : MvPolynomial ι Ω) (c : MvPolynomial ι Ω), c ≠ 0 ∧
      algClosedBase_jK Ω K₀ ι e c * k = algClosedBase_jK Ω K₀ ι e a := by
  obtain ⟨a, c, hc, hac⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι Ω) (e.symm k)
  have hcne : c ≠ 0 := nonZeroDivisors.ne_zero hc
  refine ⟨a, c, hcne, ?_⟩
  set f := algebraMap (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)) with hf
  have hfc : f c ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective (MvPolynomial ι Ω)
      (FractionRing (MvPolynomial ι Ω)))).mpr hcne
  have h1 : f a = e.symm k * f c := by
    field_simp [f] at hac ⊢
    linear_combination hac
  rw [algClosedBase_jK_apply, algClosedBase_jK_apply, h1, map_mul, AlgEquiv.apply_symm_apply,
    mul_comm]
noncomputable def algClosedBase_incl (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    (Ebar ⊗[Ω] MvPolynomial ι Ω) →ₐ[Ω] (Ebar ⊗[Ω] K₀) :=
  Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (algClosedBase_jK Ω K₀ ι e)
theorem algClosedBase_incl_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (x : Ebar) (a : MvPolynomial ι Ω) :
    algClosedBase_incl Ω Ebar K₀ ι e (x ⊗ₜ[Ω] a) = x ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e a := by
  rw [algClosedBase_incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
theorem algClosedBase_clear_gen (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (b : Ebar ⊗[Ω] K₀) :
    ∃ (c : MvPolynomial ι Ω) (b₀ : Ebar ⊗[Ω] MvPolynomial ι Ω), c ≠ 0 ∧
      algClosedBase_incl Ω Ebar K₀ ι e b₀ = (1 ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e c) * b := by
  induction b using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | tmul x k =>
      obtain ⟨a, c, hc, hck⟩ := algClosedBase_clear_one Ω K₀ ι e k
      refine ⟨c, x ⊗ₜ[Ω] a, hc, ?_⟩
      rw [algClosedBase_incl_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hck]
  | add x y hx hy =>
      obtain ⟨cx, bx, hcx, hbx⟩ := hx
      obtain ⟨cy, by', hcy, hby⟩ := hy
      refine ⟨cx * cy, ((1 : Ebar) ⊗ₜ[Ω] cy) * bx + ((1 : Ebar) ⊗ₜ[Ω] cx) * by',
        mul_ne_zero hcx hcy, ?_⟩
      have key : (1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e (cx * cy)
          = (1 ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cx)
              * ((1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cy) := by
        rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [map_add, map_mul, map_mul, algClosedBase_incl_tmul, algClosedBase_incl_tmul, hbx, hby,
        key]
      ring
theorem algClosedBase_jK_injective (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    Function.Injective (algClosedBase_jK Ω K₀ ι e) := by
  intro a b hab
  rw [algClosedBase_jK_apply, algClosedBase_jK_apply] at hab
  exact IsFractionRing.injective (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω))
    (e.injective hab)
theorem algClosedBase_incl_injective (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    Function.Injective (algClosedBase_incl Ω Ebar K₀ ι e) := by
  exact TensorProduct.map_injective_of_flat_flat (AlgHom.id Ω Ebar).toLinearMap
    (algClosedBase_jK Ω K₀ ι e).toLinearMap Function.injective_id
    (algClosedBase_jK_injective Ω K₀ ι e)
theorem algClosedBase_myPhi_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (ι : Type*) (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar) (lam : ι → Ω)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    b.repr (algClosedBase_myPhi Ω Ebar ι lam w) i
      = MvPolynomial.eval lam
          ((Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
            (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_myPhi_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul, MvPolynomial.aeval_eq_eval, mul_comm x,
        ← Algebra.smul_def, map_smul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
theorem algClosedBase_incl_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    (Algebra.TensorProduct.basis K₀ b).repr
        (Algebra.TensorProduct.comm Ω Ebar K₀ (algClosedBase_incl Ω Ebar K₀ ι e w)) i
      = algClosedBase_jK Ω K₀ ι e
          ((Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
            (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_incl_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul]
      congr 1
      rw [MvPolynomial.algebraMap_eq,
        show (MvPolynomial.C ((b.repr x) i) : MvPolynomial ι Ω)
          = algebraMap Ω (MvPolynomial ι Ω) ((b.repr x) i) from rfl,
        AlgHom.commutes]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
theorem algClosedBase_isIntegral_of_relation (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (d : ℕ) (c : ℕ → Ω) (hcd : c d ≠ 0) (β : Ebar)
    (hroot : ∑ j ∈ Finset.range (d + 1), algebraMap Ω Ebar (c j) * β ^ j = 0) :
    IsIntegral Ω β := by
  rw [← isAlgebraic_iff_isIntegral]
  refine ⟨∑ j ∈ Finset.range (d+1), Polynomial.C (c j) * Polynomial.X ^ j, ?_, ?_⟩
  · intro hp
    apply hcd
    have := congrArg (fun q => Polynomial.coeff q d) hp
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq'] using this
  · rw [map_sum, ← hroot]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
theorem algClosedBase_specialization_slice
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (u v : Ebar ⊗[Ω] MvPolynomial ι Ω) (hv : v ≠ 0)
    (d : ℕ) (a : ℕ → MvPolynomial ι Ω) (had : a d ≠ 0)
    (hrel : ∑ j ∈ Finset.range (d + 1),
        (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) :
    ∃ r : K₀, algClosedBase_incl Ω Ebar K₀ ι e u
      = (1 ⊗ₜ[Ω] r) * algClosedBase_incl Ω Ebar K₀ ι e v := by
  classical
  have : Infinite Ω := inferInstance
  set κ := Module.Free.ChooseBasisIndex Ω Ebar with hκ
  set b : Module.Basis κ Ω Ebar := Module.Free.chooseBasis Ω Ebar with hb
  set co : (Ebar ⊗[Ω] MvPolynomial ι Ω) → κ → MvPolynomial ι Ω := fun w i =>
    (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
      (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i with hco
  have hcop : ∀ w i, co w i = (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
      (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i := fun w i => by rw [hco]
  have hvc_ne : ∃ i, co v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    have h0 : (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) v) = 0 := by
      apply (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr.injective
      rw [map_zero]
      refine Finsupp.ext (fun i => ?_)
      rw [← hcop v i, hcon i, Finsupp.coe_zero, Pi.zero_apply]
    have hinj := (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω)).injective
    apply hinj
    rw [h0, map_zero]
  obtain ⟨istar, hvstar⟩ := hvc_ne
  have hkey : ∀ i, co u i * co v istar = co u istar * co v i := by
    intro i
    have := algClosedBase_mvpoly_eq_zero_of_vanish Ω ι (a d * co v istar)
      (co u i * co v istar - co u istar * co v i) (mul_ne_zero had hvstar) ?_
    · exact sub_eq_zero.mp this
    ·
      intro lam hlam
      rw [map_mul] at hlam
      have hadlam : MvPolynomial.eval lam (a d) ≠ 0 := fun h => hlam (by rw [h, zero_mul])
      have hvstarlam : MvPolynomial.eval lam (co v istar) ≠ 0 := fun h => hlam (by rw [h, mul_zero])
      set Φ := algClosedBase_myPhi Ω Ebar ι lam with hΦ
      set pu := Φ u with hpu
      set pv := Φ v with hpv
      have hpv_ne : pv ≠ 0 := by
        intro h
        apply hvstarlam
        have hb2 := algClosedBase_myPhi_repr Ω Ebar ι b lam v istar
        rw [← hΦ, ← hpv, h, ← hcop v istar] at hb2
        simpa using hb2.symm
      have hΦrel : ∑ j ∈ Finset.range (d + 1),
          algebraMap Ω Ebar (MvPolynomial.eval lam (a j)) * pu ^ j * pv ^ (d - j) = 0 := by
        have := congrArg Φ hrel
        rw [map_sum, map_zero] at this
        rw [← this]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_mul, map_mul, map_pow, map_pow, ← hpu, ← hpv]
        congr 1
        congr 1
        rw [hΦ, algClosedBase_myPhi_tmul, one_mul, MvPolynomial.aeval_eq_eval]
      set β := pu * pv⁻¹ with hβ
      have hβrel : ∑ j ∈ Finset.range (d + 1),
          algebraMap Ω Ebar (MvPolynomial.eval lam (a j)) * β ^ j = 0 := by
        have hpvd : pv ^ d ≠ 0 := pow_ne_zero d hpv_ne
        apply mul_right_cancel₀ hpvd
        rw [zero_mul, ← hΦrel, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        have hk : pv⁻¹ ^ j * pv ^ d = pv ^ (d - j) := by
          have h2 : pv ^ d = pv ^ j * pv ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
          rw [h2, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hpv_ne), one_mul]
        rw [hβ, mul_pow, mul_assoc, mul_assoc, hk, mul_assoc]
      have hβint : IsIntegral Ω β :=
        algClosedBase_isIntegral_of_relation Ω Ebar d (fun j => MvPolynomial.eval lam (a j))
          hadlam β hβrel
      obtain ⟨cc, hcc⟩ := algClosedBase_omega_alg_closed_in_Ebar Ω Ebar β hβint
      have hpu_eq : pu = cc • pv := by
        rw [Algebra.smul_def, hcc, hβ, mul_assoc, inv_mul_cancel₀ hpv_ne, mul_one]
      have hslice : ∀ i, MvPolynomial.eval lam (co u i) = cc * MvPolynomial.eval lam (co v i) := by
        intro i
        have hu := algClosedBase_myPhi_repr Ω Ebar ι b lam u i
        have hvv := algClosedBase_myPhi_repr Ω Ebar ι b lam v i
        rw [← hΦ, ← hpu, ← hcop u i] at hu
        rw [← hΦ, ← hpv, ← hcop v i] at hvv
        rw [hpu_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, hvv] at hu
        rw [← hu]
      rw [map_sub, map_mul, map_mul, hslice i, hslice istar]
      ring
  have hjvstar : algClosedBase_jK Ω K₀ ι e (co v istar) ≠ 0 := by
    exact (map_ne_zero_iff _ (algClosedBase_jK_injective Ω K₀ ι e)).2 hvstar
  set r : K₀ := algClosedBase_jK Ω K₀ ι e (co u istar) * (algClosedBase_jK Ω K₀ ι e (co v istar))⁻¹
    with hr
  refine ⟨r, ?_⟩
  have hjK : ∀ i, algClosedBase_jK Ω K₀ ι e (co u i)
      = r * algClosedBase_jK Ω K₀ ι e (co v i) := by
    intro i
    have happ := congrArg (algClosedBase_jK Ω K₀ ι e) (hkey i)
    rw [map_mul, map_mul] at happ
    rw [hr]
    field_simp
    linear_combination happ
  apply (Algebra.TensorProduct.comm Ω Ebar K₀).injective
  apply (Algebra.TensorProduct.basis K₀ b).repr.injective
  ext i
  rw [algClosedBase_incl_repr Ω Ebar K₀ ι e b u i, ← hcop u i]
  rw [map_mul]
  rw [Algebra.TensorProduct.comm_tmul]
  rw [show (r ⊗ₜ[Ω] (1 : Ebar)) * (Algebra.TensorProduct.comm Ω Ebar K₀)
      (algClosedBase_incl Ω Ebar K₀ ι e v)
      = r • (Algebra.TensorProduct.comm Ω Ebar K₀) (algClosedBase_incl Ω Ebar K₀ ι e v) from by
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
    algClosedBase_incl_repr Ω Ebar K₀ ι e b v i, ← hcop v i]
  exact hjK i
theorem algClosedBase_clear_to_relation
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (β : FractionRing (Ebar ⊗[Ω] K₀)) (hβ : IsIntegral K₀ β) :
    ∃ (u v : Ebar ⊗[Ω] MvPolynomial ι Ω) (d : ℕ) (a : ℕ → MvPolynomial ι Ω),
      v ≠ 0 ∧ a d ≠ 0 ∧
      (∑ j ∈ Finset.range (d + 1), (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) ∧
      algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e v) ≠ 0 ∧
      β * algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e v)
        = algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e u) := by
  classical
  set incl := algClosedBase_incl Ω Ebar K₀ ι e with hincl
  set jK := algClosedBase_jK Ω K₀ ι e with hjK
  set aM := algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀)) with haM
  have haM_inj : Function.Injective aM :=
    IsFractionRing.injective (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
  have hincl_inj : Function.Injective incl := algClosedBase_incl_injective Ω Ebar K₀ ι e
  have hjK_inj : Function.Injective jK := algClosedBase_jK_injective Ω K₀ ι e
  have hKB_inj : Function.Injective (algebraMap K₀ (Ebar ⊗[Ω] K₀)) :=
    (algebraMap K₀ (Ebar ⊗[Ω] K₀)).injective
  have htmul (k : K₀) : (1 : Ebar) ⊗ₜ[Ω] k = algebraMap K₀ (Ebar ⊗[Ω] K₀) k := (hAlg k).symm
  have htmul_ne (k : K₀) (hk : k ≠ 0) : (1 : Ebar) ⊗ₜ[Ω] k ≠ 0 := by
    rw [htmul]
    exact fun h => hk (hKB_inj (by rw [h, map_zero]))
  have hbridge (k : K₀) : aM ((1 : Ebar) ⊗ₜ[Ω] k)
      = algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) k := by
    rw [htmul, haM,
      ← IsScalarTower.algebraMap_apply K₀ (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀)) k]
  obtain ⟨u', v', hv'mem, hdiv⟩ :=
    IsFractionRing.div_surjective (A := Ebar ⊗[Ω] K₀) (K := FractionRing (Ebar ⊗[Ω] K₀)) β
  have hv'ne : v' ≠ 0 := nonZeroDivisors.ne_zero hv'mem
  have haMv'ne : aM v' ≠ 0 := (map_ne_zero_iff aM haM_inj).mpr hv'ne
  have hβdiv : β * aM v' = aM u' := by
    rw [← hdiv]
    exact div_mul_cancel₀ (aM u') haMv'ne
  obtain ⟨cv, v₀, hcv, hv₀⟩ := algClosedBase_clear_gen Ω Ebar K₀ ι e v'
  set w := ((1 : Ebar) ⊗ₜ[Ω] jK cv) * u' with hw
  obtain ⟨cw, u₀, hcw, hu₀⟩ := algClosedBase_clear_gen Ω Ebar K₀ ι e w
  set v : Ebar ⊗[Ω] MvPolynomial ι Ω := ((1 : Ebar) ⊗ₜ[Ω] cw) * v₀ with hv
  have hinclv : incl v = ((1 : Ebar) ⊗ₜ[Ω] jK cw) * incl v₀ := by
    rw [hv, map_mul, algClosedBase_incl_tmul]
  have hinclvne : incl v ≠ 0 := by
    rw [hinclv, hv₀]
    exact mul_ne_zero (htmul_ne _ ((map_ne_zero_iff _ hjK_inj).2 hcw))
      (mul_ne_zero (htmul_ne _ ((map_ne_zero_iff _ hjK_inj).2 hcv)) hv'ne)
  have hVne : aM (incl v) ≠ 0 := (map_ne_zero_iff aM haM_inj).mpr hinclvne
  have hMid : β * aM (incl v) = aM (incl u₀) := by
    have hawval : aM w = aM ((1:Ebar) ⊗ₜ[Ω] jK cv) * aM u' := by
      rw [hw, map_mul]
    have h1 : β * aM (incl v₀) = aM w := by
      rw [hv₀, map_mul, hawval]
      linear_combination aM ((1:Ebar) ⊗ₜ[Ω] jK cv) * hβdiv
    have hu₀val : aM (incl u₀) = aM ((1:Ebar) ⊗ₜ[Ω] jK cw) * aM w := by
      rw [hu₀, map_mul]
    rw [hinclv, map_mul, hu₀val]
    linear_combination aM ((1:Ebar) ⊗ₜ[Ω] jK cw) * h1
  have hvne : v ≠ 0 := (map_ne_zero_iff _ hincl_inj).1 hinclvne
  set p := minpoly K₀ β with hp
  have hpmon : p.Monic := minpoly.monic hβ
  set d := p.natDegree with hd
  have hpcoeffd : p.coeff d = 1 := hpmon.coeff_natDegree
  have hcd : ∀ j : ℕ, ∃ (aj cj : MvPolynomial ι Ω), cj ≠ 0 ∧ jK cj * p.coeff j = jK aj :=
    fun j => algClosedBase_clear_one Ω K₀ ι e (p.coeff j)
  choose aj cj hcjne hcjeq using hcd
  set cc : MvPolynomial ι Ω := ∏ i ∈ Finset.range (d + 1), cj i with hcc
  have hccne : cc ≠ 0 := by
    rw [hcc]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hcjne i)
  set a : ℕ → MvPolynomial ι Ω :=
    fun j => (∏ i ∈ (Finset.range (d + 1)).erase j, cj i) * aj j with ha
  have hkey : ∀ j ∈ Finset.range (d + 1), jK cc * p.coeff j = jK (a j) := by
    intro j hj
    have hsplit : cc = (∏ i ∈ (Finset.range (d + 1)).erase j, cj i) * cj j := by
      rw [hcc, Finset.prod_erase_mul _ _ hj]
    rw [hsplit, ha, map_mul, map_mul]
    rw [mul_assoc, hcjeq j]
  have had : a d ≠ 0 := by
    have hdmem : d ∈ Finset.range (d + 1) := Finset.self_mem_range_succ d
    have : jK cc = jK (a d) := by
      have := hkey d hdmem
      rwa [hpcoeffd, mul_one] at this
    have had_eq : a d = cc := (hjK_inj this).symm
    rw [had_eq]; exact hccne
  refine ⟨u₀, v, d, a, hvne, had, ?_, hVne, hMid⟩
  apply hincl_inj
  rw [map_zero]
  apply haM_inj
  rw [map_zero, map_sum, map_sum]
  have haeval : ∑ j ∈ Finset.range (d + 1),
      algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j = 0 := by
    have h0 : (Polynomial.aeval β) p = 0 := minpoly.aeval K₀ β
    rw [Polynomial.aeval_eq_sum_range] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def]
  have key : ∀ j ∈ Finset.range (d + 1),
      aM (incl ((1 ⊗ₜ[Ω] a j) * u₀ ^ j * v ^ (d - j)))
        = aM ((1 : Ebar) ⊗ₜ[Ω] jK cc)
          * (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j)
          * aM (incl v) ^ d := by
    intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : incl ((1 ⊗ₜ[Ω] a j) * u₀ ^ j * v ^ (d - j))
        = ((1 : Ebar) ⊗ₜ[Ω] jK (a j)) * incl u₀ ^ j * incl v ^ (d - j) := by
      rw [hincl, hjK]
      rw [map_mul, map_mul, map_pow, map_pow, algClosedBase_incl_tmul]
    rw [hexp, map_mul, map_mul, map_pow, map_pow]
    rw [← hMid]
    rw [mul_pow]
    have hcoeff : aM ((1 : Ebar) ⊗ₜ[Ω] jK (a j))
        = aM ((1 : Ebar) ⊗ₜ[Ω] jK cc)
          * algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) := by
      have hsplit2 : (1 : Ebar) ⊗ₜ[Ω] jK (a j)
          = ((1 : Ebar) ⊗ₜ[Ω] jK cc) * ((1 : Ebar) ⊗ₜ[Ω] p.coeff j) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← (hkey j hj)]
      rw [hsplit2, map_mul, hbridge, hbridge]
    rw [hcoeff]
    have hpow : aM (incl v) ^ j * aM (incl v) ^ (d - j) = aM (incl v) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hjle]
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl key]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [haeval, mul_zero, zero_mul]
theorem algClosedBase_alg_closed_in_fracTensor
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (β : FractionRing (Ebar ⊗[Ω] K₀)) (hβ : IsIntegral K₀ β) :
    β ∈ Set.range (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀))) := by
  classical
  obtain ⟨u, v, d, a, hv, had, hrel, hvM, hquot⟩ :=
    algClosedBase_clear_to_relation Ω Ebar K₀ ι e hAlg β hβ
  obtain ⟨r, hr⟩ := algClosedBase_specialization_slice Ω Ebar K₀ ι e u v hv d a had hrel
  refine ⟨r, ?_⟩
  set M := FractionRing (Ebar ⊗[Ω] K₀) with hM
  set B := Ebar ⊗[Ω] K₀ with hB
  have hKr : algebraMap K₀ M r = algebraMap B M (algebraMap K₀ B r) :=
    IsScalarTower.algebraMap_apply K₀ B M r
  have hImg : algebraMap B M (algClosedBase_incl Ω Ebar K₀ ι e u)
      = algebraMap B M (algebraMap K₀ B r)
        * algebraMap B M (algClosedBase_incl Ω Ebar K₀ ι e v) := by
    rw [hr, map_mul]
    congr 2
    rw [hAlg r]
  rw [← hquot] at hImg
  rw [hKr]
  exact mul_right_cancel₀ hvM hImg.symm
theorem algClosedBase_minpoly_natDegree_eq_one
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (α : FractionRing (Ebar ⊗[Ω] K₀)) (hα : IsSeparable K₀ α) :
    (minpoly K₀ α).natDegree = 1 := by
  have hint : IsIntegral K₀ α := hα.isIntegral
  obtain ⟨r, hr⟩ := algClosedBase_alg_closed_in_fracTensor Ω Ebar K₀ ι e hAlg α hint
  have hαr : α = algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) r := hr.symm
  rw [hαr, minpoly.eq_X_sub_C (FractionRing (Ebar ⊗[Ω] K₀)) r]
  simp
theorem sepClosed_K0_in_M
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k) :
    separableClosure K₀ (FractionRing (Ebar ⊗[Ω] K₀)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_separableClosure_iff] at hx
  rw [IntermediateField.mem_bot]
  have hdeg : (minpoly K₀ x).natDegree = 1 :=
    algClosedBase_minpoly_natDegree_eq_one Ω Ebar K₀ ι e hAlg x hx
  have hint : IsIntegral K₀ x := hx.isIntegral
  have hdeg1 : (minpoly K₀ x).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]; rfl
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K₀ x hdeg1
  exact ⟨y, hy⟩
theorem algClosedBase_core
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (Kt : Type*) [Field Kt] [Algebra Ω Kt] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] Kt)
    [IsDomain (Ebar ⊗[Ω] Kt)]
    (F' : Type*) [Field F'] [Algebra Ω F'] [Algebra Kt F'] [IsScalarTower Ω Kt F']
    [Algebra.IsSeparable Kt F'] [FiniteDimensional Kt F'] :
    IsDomain (Ebar ⊗[Ω] F') := by
  let algKtB : Algebra Kt (Ebar ⊗[Ω] Kt) := Algebra.TensorProduct.rightAlgebra
  set B := Ebar ⊗[Ω] Kt with hB
  have hsc : separableClosure Kt (FractionRing B) = ⊥ :=
    sepClosed_K0_in_M Ω Ebar Kt ι e (fun _ => rfl)
  have hMfield : IsField ((FractionRing B) ⊗[Kt] F') :=
    tensorSep_finite_isField' Kt (FractionRing B) hsc F'
  let : Field ((FractionRing B) ⊗[Kt] F') := hMfield.toField
  have hMdom : IsDomain ((FractionRing B) ⊗[Kt] F') := Field.isDomain
  have hBF'dom : IsDomain (B ⊗[Kt] F') := by
    let ψ : B →ₐ[Kt] (FractionRing B) := IsScalarTower.toAlgHom Kt B (FractionRing B)
    have hψinj : Function.Injective ψ := IsFractionRing.injective B (FractionRing B)
    let Φ : (B ⊗[Kt] F') →ₐ[Kt] ((FractionRing B) ⊗[Kt] F') :=
      Algebra.TensorProduct.map ψ (AlgHom.id Kt F')
    have hΦinj : Function.Injective Φ :=
      TensorProduct.map_injective_of_flat_flat ψ.toLinearMap (AlgHom.id Kt F').toLinearMap
        hψinj Function.injective_id
    exact Function.Injective.isDomain Φ.toRingHom hΦinj
  have eglue : (Ebar ⊗[Ω] Kt) ⊗[Kt] F' ≃+* Ebar ⊗[Ω] F' := by
    have hmap : ∀ x : Kt, (algebraMap Kt (Ebar ⊗[Ω] Kt)) x = 1 ⊗ₜ[Ω] x := fun x => rfl
    have einner : (Ebar ⊗[Ω] Kt) ≃ₐ[Kt] (Kt ⊗[Ω] Ebar) :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm Ω Ebar Kt).toRingEquiv)
        (by intro x; rw [hmap]; simp)
    have e0 := Algebra.TensorProduct.comm Kt (Ebar ⊗[Ω] Kt) F'
    have e1 := Algebra.TensorProduct.congr (AlgEquiv.refl (R := Kt) (A₁ := F')) einner
    have e2 := Algebra.TensorProduct.cancelBaseChange Ω Kt Kt F' Ebar
    have e3 := Algebra.TensorProduct.comm Ω F' Ebar
    exact (((e0.trans e1).trans e2).toRingEquiv).trans e3.toRingEquiv
  exact eglue.symm.toMulEquiv.isDomain (B ⊗[Kt] F')
theorem algClosedBase_tensor_isDomain
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (F' : Type*) [Field F'] [Algebra Ω F']
    (hfg : (⊤ : IntermediateField Ω F').FG) :
    IsDomain (Ebar ⊗[Ω] F') := by
  have : PerfectField Ω := inferInstance
  have hEFT : Algebra.EssFiniteType Ω F' := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, htb, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField Ω F'
  set K₀ := IntermediateField.adjoin Ω (↑s : Set F') with hK₀
  have h1 := htb.isAlgebraic
  have hsepI : Algebra.IsSeparable ↥K₀ F' := hsep
  have halg : Algebra.IsAlgebraic ↥K₀ F' := by
    constructor; intro x
    rw [hK₀, IntermediateField.isAlgebraic_adjoin_iff]
    have hx := h1.isAlgebraic x
    have heq : Set.range (Subtype.val : (↑s:Set F')→F') = (↑s : Set F') := Subtype.range_coe
    exact heq ▸ hx
  have hEFTk : Algebra.EssFiniteType ↥K₀ F' := Algebra.EssFiniteType.of_comp Ω ↥K₀ F'
  have hfinK0 : Module.Finite ↥K₀ F' := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hai : AlgebraicIndependent Ω (Subtype.val : (↑s:Set F')→F') := htb.left
  have hadj : IntermediateField.adjoin Ω (Set.range (Subtype.val : (↑s:Set F')→F')) = K₀ := by
    rw [hK₀, Subtype.range_coe]
  have efield : FractionRing (MvPolynomial (↑s:Set F') Ω) ≃ₐ[Ω] ↥K₀ :=
    hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)
  set Kt := FractionRing (MvPolynomial (↑s:Set F') Ω) with hKt
  let algKtF' : Algebra Kt F' := RingHom.toAlgebra ((algebraMap ↥K₀ F').comp efield.toRingHom)
  have hKtmap : ∀ c : Kt, (algebraMap Kt F') c = (algebraMap ↥K₀ F') (efield c) := fun c => rfl
  have hstΩ : IsScalarTower Ω Kt F' := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    rw [hKtmap (algebraMap Ω Kt x), AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply Ω ↥K₀ F']
  have hsepKt : Algebra.IsSeparable Kt F' :=
    Algebra.IsSeparable.of_equiv_equiv efield.symm.toRingEquiv (RingEquiv.refl F')
      (by ext c; change (algebraMap Kt F') (efield.symm c) = (algebraMap ↥K₀ F') c
          rw [hKtmap, AlgEquiv.apply_symm_apply])
  have hfinKt : FiniteDimensional Kt F' := by
    show Module.Finite Kt F'
    rw [Module.finite_def, Submodule.fg_def]
    obtain ⟨b, hb⟩ : (⊤ : Submodule ↥K₀ F').FG := (Module.finite_def.mp hfinK0)
    refine ⟨(b : Set F'), b.finite_toSet, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hxK0 : x ∈ Submodule.span ↥K₀ (b : Set F') := by rw [hb]; trivial
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span Kt (b : Set F'))
      ?_ ?_ ?_ ?_ hxK0
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
    · intro a y _ hy
      have hrw : a • y = (efield.symm a) • y := by
        rw [Algebra.smul_def, Algebra.smul_def, hKtmap, AlgEquiv.apply_symm_apply]
      rw [hrw]; exact Submodule.smul_mem _ _ hy
  have hBdom : IsDomain (Ebar ⊗[Ω] Kt) :=
    finite_separableClosure_kernel_aux_domain Ω (↑s:Set F') Ebar
  exact algClosedBase_core Ω Ebar Kt (↑s : Set F') (AlgEquiv.refl) F'
theorem tensorAlgClosed_algClosedBase_isDomain
    (P : Type*) [Field P]
    (Ω : Type*) [Field Ω] [Algebra P Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar] [Algebra P Ebar] [IsScalarTower P Ω Ebar]
    [IsAlgClosed Ebar]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hF : IsField (Ω ⊗[P] L')) :
    IsDomain (Ebar ⊗[P] L') := by
  let : Field (Ω ⊗[P] L') := hF.toField
  have e : (Ebar ⊗[Ω] (Ω ⊗[P] L')) ≃ₐ[Ebar] (Ebar ⊗[P] L') :=
    Algebra.TensorProduct.cancelBaseChange P Ω Ebar Ebar L'
  suffices h : IsDomain (Ebar ⊗[Ω] (Ω ⊗[P] L')) by
    exact e.symm.toMulEquiv.isDomain (Ebar ⊗[Ω] (Ω ⊗[P] L'))
  have hfgF : (⊤ : IntermediateField Ω (Ω ⊗[P] L')).FG := algClosure_tensor_fg P Ω L' hfg hF
  exact algClosedBase_tensor_isDomain Ω Ebar (Ω ⊗[P] L') hfgF
theorem tensorAlgClosed_perfectBase_isDomain
    (P : Type*) [Field P] [PerfectField P]
    (Ebar : Type*) [Field Ebar] [Algebra P Ebar] [IsAlgClosed Ebar]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hsc : separableClosure P L' = ⊥) :
    IsDomain (Ebar ⊗[P] L') := by
  set Ω : Type _ := ↥(algebraicClosure P Ebar) with hΩ
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := P) (K := Ω)
  have : Algebra.IsSeparable P Ω := inferInstance
  have : Algebra.IsAlgebraic P Ω := inferInstance
  have hF : IsField (Ω ⊗[P] L') :=
    perfectBase_algClosure_tensor_isField P Ω L' hsc
  exact tensorAlgClosed_algClosedBase_isDomain P Ω Ebar L' hfg hF
end
end PortModule3
section PortModule4
section
open scoped TensorProduct
universe uLs uEbar uL
theorem irreducibleSpace_of_surjective_nilKer {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hsurj : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical A)
    (hB : IrreducibleSpace (PrimeSpectrum B)) : IrreducibleSpace (PrimeSpectrum A) := by
  have hbij := PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hker
  let e : (A ⧸ RingHom.ker f) ≃+* B := RingHom.quotientKerEquivOfSurjective hsurj
  have hb2 : Function.Surjective
      (PrimeSpectrum.comap (e.toRingHom : (A ⧸ RingHom.ker f) →+* B)) := by
    intro x
    refine ⟨PrimeSpectrum.comap e.symm.toRingHom x, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]; simp
  have hcomp : Function.Surjective
      (PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker f)) ∘ PrimeSpectrum.comap e.toRingHom) :=
    hbij.right.comp hb2
  have heq : (PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker f)) ∘ PrimeSpectrum.comap
      e.toRingHom)
      = PrimeSpectrum.comap f := by rw [← PrimeSpectrum.comap_comp]; congr 1
  rw [heq] at hcomp
  exact Function.Surjective.irreducibleSpace (PrimeSpectrum.continuous_comap _) hcomp
private theorem toLinearMap_map_id_eq_lTensor {R S A B D : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [CommRing D] [Algebra R S] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] [Algebra R B] [Algebra R D] (g : B →ₐ[R] D) :
    (Algebra.TensorProduct.map (AlgHom.id S A) g).toLinearMap = LinearMap.lTensor A g.toLinearMap :=
  rfl
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem perfectBase_fg_assemble
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L']
    (g : ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) →ₐ[↥(perfectClosure Ls Ebar)] L')
    (hsurj : Function.Surjective g)
    (hker : RingHom.ker g.toRingHom ≤ nilradical ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L))
    (hdom : IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  set P := ↥(perfectClosure Ls Ebar) with hP
  have estar := Algebra.TensorProduct.cancelBaseChange Ls P Ebar Ebar L
  let gM := Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) g
  let gL : (P ⊗[Ls] L) →ₗ[P] L' := g.toLinearMap
  let kL : (LinearMap.ker gL) →ₗ[P] (P ⊗[Ls] L) := (LinearMap.ker gL).subtype
  let g2 := gM.comp estar.symm.toAlgHom
  have : IsDomain (Ebar ⊗[P] L') := hdom
  have hBirr : IrreducibleSpace (PrimeSpectrum (Ebar ⊗[P] L')) := PrimeSpectrum.irreducibleSpace
  have hgMsurj : Function.Surjective gM := by
    change Function.Surjective (LinearMap.lTensor Ebar gL)
    exact LinearMap.lTensor_surjective Ebar hsurj
  have hg2surj : Function.Surjective g2 := hgMsurj.comp estar.symm.surjective
  have : Module.Flat P Ebar := inferInstance
  have hExact : Function.Exact kL gL := LinearMap.exact_subtype_ker_map gL
  have hExactE : Function.Exact (LinearMap.lTensor Ebar kL) (LinearMap.lTensor Ebar gL) :=
    @Module.Flat.lTensor_exact P Ebar
      (inferInstance : CommRing P) (inferInstance : AddCommGroup Ebar)
      (inferInstance : Module P Ebar) (inferInstance : Module.Flat P Ebar)
      (LinearMap.ker gL) (P ⊗[Ls] L) L'
      (inferInstance : AddCommGroup (LinearMap.ker gL))
      (inferInstance : AddCommGroup (P ⊗[Ls] L)) (inferInstance : AddCommGroup L')
      (inferInstance : Module P (LinearMap.ker gL))
      (inferInstance : Module P (P ⊗[Ls] L)) (inferInstance : Module P L')
      kL gL hExact
  have hgen : ∀ v,
      IsNilpotent (estar (LinearMap.lTensor Ebar kL v)) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul e x =>
        simp only [LinearMap.lTensor_tmul, kL, Submodule.subtype_apply]
        have hxnil : IsNilpotent ((x : P ⊗[Ls] L)) := by
          apply hker
          have hx2 : g.toLinearMap (x : P ⊗[Ls] L) = 0 := x.property
          simp [AlgHom.toRingHom_eq_coe]
        obtain ⟨n, hn⟩ := hxnil
        refine IsNilpotent.map ?_ estar.toRingHom
        refine ⟨n, ?_⟩
        have hpow := Algebra.TensorProduct.tmul_pow
          (R := P) (A := Ebar) (B := P ⊗[Ls] L) e (x : P ⊗[Ls] L) n
        exact hpow.trans (by rw [hn, TensorProduct.tmul_zero])
    | add a b ha hb =>
        simp only [map_add]
        exact Commute.isNilpotent_add (Commute.all _ _) ha hb
  have hker2 : RingHom.ker g2.toRingHom ≤ nilradical (Ebar ⊗[Ls] L) := by
    intro u hu
    rw [RingHom.mem_ker] at hu
    have hu0 : gM (estar.symm u) = 0 := hu
    have hwk : LinearMap.lTensor Ebar gL (estar.symm u) = 0 := by
      change gM (estar.symm u) = 0
      exact hu0
    obtain ⟨v, hv⟩ := (hExactE (estar.symm u)).mp hwk
    rw [mem_nilradical]
    have hue : u = estar (estar.symm u) := by rw [AlgEquiv.apply_symm_apply]
    rw [hue, ← hv]
    exact hgen v
  exact irreducibleSpace_of_surjective_nilKer g2.toRingHom hg2surj hker2 hBirr
theorem reducedQuotient_isField_of_qpow
    (L : Type*) [Field L] (T : Type*) [CommRing T] [Algebra L T]
    (q : ℕ) (hq : 1 ≤ q)
    (hkey : ∀ t : T, ∃ n : ℕ, t ^ (q ^ n) ∈ (algebraMap L T).range)
    [hprime : (nilradical T).IsPrime] :
    IsField (T ⧸ nilradical T) := by
  set N := nilradical T with hN
  have : N.IsPrime := hprime
  have : IsDomain (T ⧸ N) := Ideal.Quotient.isDomain N
  have hinj : Function.Injective (algebraMap L (T ⧸ N)) :=
    (algebraMap L (T ⧸ N)).injective
  have : Algebra.IsIntegral L (T ⧸ N) := by
    constructor
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, a, ha⟩ := hkey t
    refine ⟨Polynomial.X ^ (q ^ n) - Polynomial.C a, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub_C
      exact (Nat.one_le_iff_ne_zero).mp (Nat.one_le_pow _ _ hq)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have : (Ideal.Quotient.mk N) t ^ (q ^ n) = algebraMap L (T ⧸ N) a := by
        rw [← map_pow]
        show (Ideal.Quotient.mk N) (t ^ (q^n)) = (Ideal.Quotient.mk N) (algebraMap L T a)
        rw [ha]
      rw [this]; ring
  exact (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField L)
theorem tensor_qpow_mem_rightRange
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P] [IsPurelyInseparable Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (q : ℕ) [ExpChar Ls q] :
    letI : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
    ∀ z : P ⊗[Ls] L, ∃ n : ℕ, z ^ (q ^ n) ∈ (algebraMap L (P ⊗[Ls] L)).range := by
  let : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  set R := P ⊗[Ls] L with hR
  have hqne : q ≠ 0 := (expChar_pos Ls q).ne'
  have e1 : ∀ (l : L), (algebraMap L R) l = 1 ⊗ₜ[Ls] l := fun l => rfl
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b x =>
      obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls q b
      refine ⟨n, c • x ^ (q ^ n), ?_⟩
      rw [Algebra.TensorProduct.tmul_pow, ← hc, e1,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z w hz hw =>
      obtain ⟨nz, hnz⟩ := hz
      obtain ⟨nw, hnw⟩ := hw
      refine ⟨max nz nw, ?_⟩
      have : ExpChar R q := expChar_of_injective_ringHom (algebraMap Ls R).injective q
      have hmono : ∀ (u : R) (k m : ℕ), u ^ (q ^ k) ∈ (algebraMap L R).range → k ≤ m →
          u ^ (q ^ m) ∈ (algebraMap L R).range := fun u k m hk hkm => by
        rw [show u ^ (q ^ m) = (u ^ (q ^ k)) ^ (q ^ (m - k)) by
          rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]]
        exact Subring.pow_mem _ hk _
      have hadd : (z + w) ^ (q ^ (max nz nw))
          = z ^ (q ^ (max nz nw)) + w ^ (q ^ (max nz nw)) := by
        have := (iterateFrobenius R q (max nz nw)).map_add z w
        simpa [iterateFrobenius_def] using this
      rw [hadd]
      refine Subring.add_mem _ ?_ ?_
      · exact hmono z nz _ hnz (le_max_left _ _)
      · exact hmono w nw _ hnw (le_max_right _ _)
theorem nilradicalIsPrime_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hB : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  have h1 : nilradical A = Ideal.comap (e : A →+* B) (nilradical B) := by
    rw [nilradical, nilradical, Ideal.comap_radical]
    congr 1
    rw [show (0 : Ideal A) = ⊥ from rfl, show (0 : Ideal B) = ⊥ from rfl]
    exact (Ideal.comap_bot_of_injective (e : A →+* B) e.injective).symm
  rw [h1]
  exact Ideal.IsPrime.comap _
theorem fg_top_of_span_adjoin
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (L' : Type*) [Field L'] [Algebra P L']
    (φ : L →+* L')
    (s : Finset L) (hs : IntermediateField.adjoin Ls (s : Set L) = ⊤)
    (hLs : ∀ c : Ls, φ (algebraMap Ls L c) ∈ Set.range (algebraMap P L'))
    (hspan : Submodule.span P (Set.range φ) = ⊤) :
    (⊤ : IntermediateField P L').FG := by
  classical
  refine ⟨s.image φ, ?_⟩
  set K := IntermediateField.adjoin P ((s.image φ : Finset L') : Set L') with hK
  have hsK : (φ '' (s : Set L)) ⊆ (K : Set L') := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply IntermediateField.subset_adjoin
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, rfl⟩
  have hφL : ∀ l : L, φ l ∈ K := by
    have hcomap :
        (IntermediateField.adjoin Ls (s : Set L)).toSubfield ≤ Subfield.comap φ K.toSubfield := by
      apply IntermediateField.adjoin_le_subfield
      · intro y hy
        obtain ⟨c, rfl⟩ := hy
        simp only [SetLike.mem_coe, Subfield.mem_comap]
        obtain ⟨p, hp⟩ := hLs c
        rw [← hp]
        exact K.algebraMap_mem p
      · intro y hy
        simp only [SetLike.mem_coe, Subfield.mem_comap]
        exact hsK ⟨y, hy, rfl⟩
    rw [hs] at hcomap
    intro l
    have : l ∈ Subfield.comap φ K.toSubfield := hcomap (by trivial)
    rwa [Subfield.mem_comap] at this
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span P (Set.range φ) := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨l, rfl⟩; exact hφL l
  · exact zero_mem _
  · intro a b _ _ ha hb; exact add_mem ha hb
  · intro p a _ ha; exact Submodule.smul_mem K.toSubmodule p ha
theorem span_range_includeRight_map_eq_top
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (L' : Type*) [CommRing L'] [Algebra P L']
    (g : (P ⊗[Ls] L) →ₐ[P] L') (hg : Function.Surjective g) :
    Submodule.span P (Set.range (fun l : L => g (1 ⊗ₜ[Ls] l))) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨t, rfl⟩ := hg y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p l =>
      have hpt : (p ⊗ₜ[Ls] l : P ⊗[Ls] L) = p • (1 ⊗ₜ[Ls] l) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hpt, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
theorem separableClosure_eq_bot_of_le
    (Ls : Type*) [Field Ls] (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) (M : IntermediateField Ls L) :
    separableClosure Ls ↥M = ⊥ := by
  refine eq_bot_iff.mpr (fun x hx => ?_)
  rw [mem_separableClosure_iff] at hx
  have hsep : IsSeparable Ls (M.val x) := hx.map M.val M.val.injective
  have hmem : M.val x ∈ separableClosure Ls L := by
    rw [mem_separableClosure_iff]; exact hsep
  rw [hsc, IntermediateField.mem_bot] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [IntermediateField.mem_bot]
  refine ⟨y, M.val.injective ?_⟩
  have : M.val (algebraMap Ls ↥M y) = M.val x := by
    rw [M.val.commutes y]; exact hy
  exact this
open IntermediateField in
theorem qpow_mem_of_integral_sepBot
    (Ls : Type*) [Field Ls] (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) (q : ℕ) [ExpChar Ls q]
    (l : L) (halg : IsIntegral Ls l) :
    ∃ b, l ^ (q ^ b) ∈ (algebraMap Ls L).range := by
  have : Algebra.IsAlgebraic Ls ↥Ls⟮l⟯ := IntermediateField.isAlgebraic_adjoin_simple halg
  have hscM : separableClosure Ls ↥Ls⟮l⟯ = ⊥ := separableClosure_eq_bot_of_le Ls L hsc Ls⟮l⟯
  have : IsPurelyInseparable Ls ↥Ls⟮l⟯ := (separableClosure.eq_bot_iff).mp hscM
  obtain ⟨b, c, hc⟩ := IsPurelyInseparable.pow_mem Ls q (IntermediateField.AdjoinSimple.gen Ls l)
  refine ⟨b, c, ?_⟩
  have hmap :
      (algebraMap (↥Ls⟮l⟯) L) ((IntermediateField.AdjoinSimple.gen Ls l) ^ (q ^ b))
        = l ^ (q ^ b) := by
    rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [← hmap, ← hc, ← IsScalarTower.algebraMap_apply Ls (↥Ls⟮l⟯) L c]
theorem qpow_mem_imp_mem_of_perfect
    (P : Type*) [Field P] [PerfectField P] (E : Type*) [Field E] [Algebra P E]
    (q : ℕ) [ExpChar P q] (x : E)
    (M : ℕ) (hp : x ^ (q ^ M) ∈ (algebraMap P E).range) :
    x ∈ (algebraMap P E).range := by
  have : ExpChar E q := expChar_of_injective_ringHom (algebraMap P E).injective q
  have : PerfectRing P q := PerfectField.toPerfectRing q
  obtain ⟨p, hp⟩ := hp
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv P q M).surjective p
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hy
  refine ⟨y, ?_⟩
  have h2 : x ^ (q ^ M) = (algebraMap P E y) ^ (q ^ M) := by
    rw [← hp, ← hy, map_pow]
  have hinj : Function.Injective (iterateFrobenius E q M) :=
    (iterateFrobenius E q M).injective
  apply hinj
  rw [iterateFrobenius_def, iterateFrobenius_def, ← h2]
theorem perfectBase_reducedQuotient_sepClosed
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    [IsPurelyInseparable Ls P] [PerfectField P]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥)
    (L' : Type*) [Field L'] [Algebra P L']
    (g : (P ⊗[Ls] L) →ₐ[P] L')
    (hsurj : Function.Surjective g) :
    separableClosure P L' = ⊥ := by
  obtain ⟨q, hq⟩ := ExpChar.exists Ls
  have : ExpChar Ls q := hq
  have : ExpChar P q := expChar_of_injective_ringHom (algebraMap Ls P).injective q
  let instLalg : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  let instLsL' : Algebra Ls L' := ((algebraMap P L').comp (algebraMap Ls P)).toAlgebra
  have : IsScalarTower Ls P L' := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  set ψ : L →ₐ[Ls] L' := (g.restrictScalars Ls).comp Algebra.TensorProduct.includeRight with hψ
  let instLL' : Algebra L L' := ψ.toRingHom.toAlgebra
  have hstLL' : IsScalarTower Ls L L' :=
    IsScalarTower.of_algebraMap_eq fun c => (AlgHom.commutes ψ c).symm
  have hPint : Algebra.IsIntegral Ls P := inferInstance
  have hLalgmap : (algebraMap L L') = (ψ : L →+* L') := rfl
  have hpiLL' : ∀ x : L', ∃ a : ℕ, x ^ (q ^ a) ∈ (algebraMap L L').range := by
    intro x
    obtain ⟨t, rfl⟩ := hsurj x
    obtain ⟨a, ht⟩ := tensor_qpow_mem_rightRange Ls P L q t
    refine ⟨a, ?_⟩
    obtain ⟨l, hl⟩ := ht
    refine ⟨l, ?_⟩
    rw [hLalgmap]
    show ψ l = g t ^ (q ^ a)
    rw [hψ]
    show (g.restrictScalars Ls) (Algebra.TensorProduct.includeRight l) = g t ^ (q ^ a)
    rw [← map_pow]
    show g (Algebra.TensorProduct.includeRight l) = g (t ^ (q ^ a))
    have hcast : (Algebra.TensorProduct.includeRight l : P ⊗[Ls] L) = t ^ (q ^ a) := hl
    rw [hcast]
  rw [eq_bot_iff]
  intro x hx
  rw [mem_separableClosure_iff] at hx
  have hxint : IsIntegral P x := hx.isIntegral
  obtain ⟨a, l, hl⟩ := hpiLL' x
  have hxqa : x ^ (q ^ a) = algebraMap L L' l := hl.symm
  have hint1 : IsIntegral P (x ^ (q ^ a)) := hxint.pow _
  have hint2 : IsIntegral Ls (x ^ (q ^ a)) := isIntegral_trans _ hint1
  rw [hxqa] at hint2
  have hlLs : IsIntegral Ls l :=
    IsIntegral.tower_bot (A := L) (B := L') (by rw [hLalgmap]; exact ψ.injective) hint2
  obtain ⟨b, c, hc⟩ := qpow_mem_of_integral_sepBot Ls L hsc q l hlLs
  have hxP : x ^ (q ^ (a + b)) ∈ (algebraMap P L').range := by
    refine ⟨algebraMap Ls P c, ?_⟩
    have e : x ^ (q ^ (a + b)) = (x ^ (q ^ a)) ^ (q ^ b) := by
      rw [← pow_mul, ← pow_add]
    rw [e, hxqa, ← map_pow, ← hc, hLalgmap]
    show algebraMap P L' (algebraMap Ls P c) = ψ (algebraMap Ls L c)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply Ls P L' c]
  rw [IntermediateField.mem_bot]
  exact qpow_mem_imp_mem_of_perfect P L' q x (a + b) hxP
theorem perfectBase_reducedQuotient_field_abstract
    (Ls : Type uLs) [Field Ls] (P : Type uEbar) [Field P] [Algebra Ls P]
    [IsPurelyInseparable Ls P] [PerfectField P]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥)
    (hirrLP : IrreducibleSpace (PrimeSpectrum (L ⊗[Ls] P))) :
    ∃ (L' : Type (max uEbar uL)) (_ : Field L')
        (_ : Algebra P L')
        (g : (P ⊗[Ls] L) →ₐ[P] L'),
        Function.Surjective g ∧
        RingHom.ker g.toRingHom ≤ nilradical (P ⊗[Ls] L) ∧
        (⊤ : IntermediateField P L').FG ∧
        separableClosure P L' = ⊥ := by
  let instLalg : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨q, hq⟩ := ExpChar.exists Ls
  have : ExpChar Ls q := hq
  have hq1 : 1 ≤ q := expChar_pos Ls q
  have hprime : (nilradical (P ⊗[Ls] L)).IsPrime := by
    have hpB : (nilradical (L ⊗[Ls] P)).IsPrime :=
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).mp hirrLP
    exact nilradicalIsPrime_of_ringEquiv
      (Algebra.TensorProduct.comm Ls P L).toRingEquiv hpB
  have hkey := tensor_qpow_mem_rightRange Ls P L q
  have hisfield : IsField ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) :=
    reducedQuotient_isField_of_qpow L (P ⊗[Ls] L) q hq1 hkey
  let fieldInst : Field ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) := hisfield.toField
  set g : (P ⊗[Ls] L) →ₐ[P] ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) :=
    Ideal.Quotient.mkₐ P (nilradical (P ⊗[Ls] L)) with hg
  have hsurj : Function.Surjective g := Ideal.Quotient.mkₐ_surjective P _
  have hker : RingHom.ker g.toRingHom ≤ nilradical (P ⊗[Ls] L) := by
    have hk : RingHom.ker g.toRingHom = nilradical (P ⊗[Ls] L) := by
      rw [hg, AlgHom.toRingHom_eq_coe]
      ext x
      rw [RingHom.mem_ker]
      show (Ideal.Quotient.mk _) x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [hk]
  refine ⟨(P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L), fieldInst, inferInstance, g, hsurj, hker, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hfgL
    refine fg_top_of_span_adjoin Ls P L _ ((g : (P ⊗[Ls] L) →+* _).comp
      (Algebra.TensorProduct.includeRight : L →ₐ[Ls] (P ⊗[Ls] L)).toRingHom) s hs ?_ ?_
    · intro c
      refine ⟨algebraMap Ls P c, ?_⟩
      rw [RingHom.comp_apply]
      show algebraMap P ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) (algebraMap Ls P c)
        = g (Algebra.TensorProduct.includeRight (algebraMap Ls L c))
      have h1 : (Algebra.TensorProduct.includeRight (algebraMap Ls L c) : P ⊗[Ls] L)
          = algebraMap P (P ⊗[Ls] L) (algebraMap Ls P c) := by
        rw [Algebra.TensorProduct.includeRight_apply,
          ← IsScalarTower.algebraMap_apply Ls P (P ⊗[Ls] L) c,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
      rw [h1, AlgHom.commutes]
    · exact span_range_includeRight_map_eq_top Ls P L _ g hsurj
  · exact perfectBase_reducedQuotient_sepClosed Ls P L hsc _ g hsurj
theorem perfectBase_reducedQuotient_field
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥) :
    ∃ (L' : Type (max uEbar uL)) (_ : Field L')
        (_ : Algebra (↥(perfectClosure Ls Ebar)) L')
        (g : ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) →ₐ[↥(perfectClosure Ls Ebar)] L'),
        Function.Surjective g ∧
        RingHom.ker g.toRingHom ≤ nilradical ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) ∧
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG ∧
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ := by
  have hirrLP : IrreducibleSpace (PrimeSpectrum (L ⊗[Ls] (↥(perfectClosure Ls Ebar)))) :=
    irreducibleSpace_baseChange_purelyInseparable Ls L (↥(perfectClosure Ls Ebar))
  exact perfectBase_reducedQuotient_field_abstract Ls (↥(perfectClosure Ls Ebar)) L hfgL hsc hirrLP
theorem tensorAlgClosed_perfectBase_irreducible_fg
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥)
    (hA2 : ∀ (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L'],
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG →
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ →
        IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  obtain ⟨L', _, _, g, hsurj, hker, hfg', hsc'⟩ :=
    perfectBase_reducedQuotient_field Ls Ebar L hfgL hsc
  have hdom : IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L') := hA2 L' hfg' hsc'
  exact perfectBase_fg_assemble Ls Ebar L L' g hsurj hker hdom
theorem tensorAlgClosed_perfectBase_irreducible_colimit
    (Ls : Type*) [Field Ls] (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hFG : ∀ (M : IntermediateField Ls L), M.FG →
        IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] ↥M))) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  let φ : (M : IntermediateField Ls L) → (Ebar ⊗[Ls] ↥M →ₐ[Ebar] (Ebar ⊗[Ls] L)) :=
    fun M => Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) M.val
  have hφinj : ∀ (M : IntermediateField Ls L), Function.Injective (φ M) := by
    intro M
    have key : (φ M).toLinearMap = LinearMap.lTensor Ebar (M.val.toLinearMap) :=
      toLinearMap_map_id_eq_lTensor M.val
    rw [show ⇑(φ M) = ⇑(LinearMap.lTensor Ebar (M.val.toLinearMap)) from by rw [← key]; rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ M.val.injective
  have hmono : ∀ (M₁ M₂ : IntermediateField Ls L), M₁ ≤ M₂ →
      (φ M₁).range ≤ (φ M₂).range := by
    intro M₁ M₂ h
    have hfac : φ M₁ = (φ M₂).comp
        (Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) (M₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  have hcov : ∀ x : Ebar ⊗[Ls] L, ∃ M : IntermediateField Ls L, M.FG ∧ x ∈ (φ M).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, IntermediateField.fg_bot, Subalgebra.zero_mem _⟩
    | tmul e s =>
        refine ⟨IntermediateField.adjoin Ls {s}, ?_, ?_⟩
        · have h := IntermediateField.fg_adjoin_finset (F := Ls) ({s} : Finset L)
          rw [Finset.coe_singleton] at h
          exact h
        · refine ⟨e ⊗ₜ[Ls] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin Ls {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨M₁, hM₁, haM₁⟩ := ha
        obtain ⟨M₂, hM₂, hbM₂⟩ := hb
        refine ⟨M₁ ⊔ M₂, IntermediateField.fg_sup hM₁ hM₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono M₁ (M₁ ⊔ M₂) le_sup_left haM₁)
          (hmono M₂ (M₁ ⊔ M₂) le_sup_right hbM₂)
  have hreflect : ∀ (M : IntermediateField Ls L) (u : Ebar ⊗[Ls] ↥M),
      IsNilpotent (φ M u) → IsNilpotent u := by
    intro M u h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, hφinj M ?_⟩
    have e1 : (φ M).toRingHom (u ^ n) = ((φ M).toRingHom u) ^ n := map_pow (φ M).toRingHom u n
    show (φ M).toRingHom (u ^ n) = (φ M).toRingHom 0
    rw [map_zero, e1]
    exact hn
  constructor
  · rw [Ideal.ne_top_iff_one, mem_nilradical]
    exact not_isNilpotent_one
  · intro a b hab
    rw [mem_nilradical] at hab
    obtain ⟨Ma, hMa, ha⟩ := hcov a
    obtain ⟨Mb, hMb, hb⟩ := hcov b
    set M := Ma ⊔ Mb with hM
    have hMfg : M.FG := IntermediateField.fg_sup hMa hMb
    have haM : a ∈ (φ M).range := hmono Ma M le_sup_left ha
    have hbM : b ∈ (φ M).range := hmono Mb M le_sup_right hb
    obtain ⟨a', ha'⟩ := haM
    obtain ⟨b', hb'⟩ := hbM
    have ha'' : (φ M) a' = a := ha'
    have hb'' : (φ M) b' = b := hb'
    have hMprime : (nilradical (Ebar ⊗[Ls] ↥M)).IsPrime := by
      rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      exact hFG M hMfg
    have hab' : IsNilpotent (a' * b') := hreflect M _ (by rwa [map_mul, ha'', hb''])
    have hmem : a' * b' ∈ nilradical (Ebar ⊗[Ls] ↥M) := mem_nilradical.mpr hab'
    have hpush : ∀ x : Ebar ⊗[Ls] ↥M, x ∈ nilradical (Ebar ⊗[Ls] ↥M) →
        φ M x ∈ nilradical (Ebar ⊗[Ls] L) := fun x hx =>
      mem_nilradical.mpr ((mem_nilradical.mp hx).map (φ M).toRingHom)
    rcases hMprime.mem_or_mem hmem with h | h
    · exact Or.inl (ha'' ▸ hpush _ h)
    · exact Or.inr (hb'' ▸ hpush _ h)
theorem tensorAlgClosed_irreducible_of_perfectBase_domain
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥)
    (hA2 : ∀ (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L'],
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG →
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ →
        IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  refine tensorAlgClosed_perfectBase_irreducible_colimit Ls Ebar L ?_
  intro M hfgM
  have : Algebra.EssFiniteType Ls ↥M := IntermediateField.essFiniteType_iff.mpr hfgM
  have hfgTop : (⊤ : IntermediateField Ls ↥M).FG := IntermediateField.fg_top Ls ↥M
  have hscM : separableClosure Ls ↥M = ⊥ := separableClosure_eq_bot_of_le Ls L hsc M
  exact tensorAlgClosed_perfectBase_irreducible_fg Ls Ebar ↥M hfgTop hscM hA2
theorem tensorAlgClosed_irreducible_of_sepClosed
    (Ls : Type*) [Field Ls] (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  have : PerfectField (↥(perfectClosure Ls Ebar)) := inferInstance
  refine tensorAlgClosed_irreducible_of_perfectBase_domain Ls Ebar L hsc ?_
  intro L' _ _ hfg hsc'
  exact tensorAlgClosed_perfectBase_isDomain (↥(perfectClosure Ls Ebar)) Ebar L' hfg hsc'
theorem tensorField_irreducible_of_sepClosed
    (Ls : Type*) [Field Ls] (E : Type*) [Field E] [Algebra Ls E]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (E ⊗[Ls] L)) := by
  have hEbar : IrreducibleSpace (PrimeSpectrum ((AlgebraicClosure E) ⊗[Ls] L)) :=
    tensorAlgClosed_irreducible_of_sepClosed Ls (AlgebraicClosure E) L hsc
  exact tensorField_irreducible_descent_of_algClosure Ls E (AlgebraicClosure E) L hEbar
theorem geomPure_baseChange_irreducible
    (Ls : Type*) [Field Ls] (B : Type*) [CommRing B] [IsDomain B] [Algebra Ls B]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (B ⊗[Ls] L)) :=
  tensor_irreducible_of_fractionRing Ls B L
    (tensorField_irreducible_of_sepClosed Ls (FractionRing B) L hsc)
end
end PortModule4
section PortModule5
end PortModule5
section PortModule6
section
universe u
namespace Stacks.Irreducibility.SeparableCriteria
open AlgebraicGeometry CommRingCat TensorProduct
section Nilradical
variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
private theorem nilradical_eq_comap (φ : F) (hφ : RingHom.ker φ ≤ nilradical A) :
    nilradical A = (nilradical B).comap φ := by
  rw [nilradical, nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.zero_eq_bot,
    ← RingHom.ker_eq_comap_bot]
  exact le_antisymm (Ideal.radical_mono bot_le)
    (Ideal.radical_idem (⊥ : Ideal A) ▸ Ideal.radical_mono hφ)
theorem nilradical_eq_comap_of_injective (φ : F) (hφ : Function.Injective φ) :
    nilradical A = (nilradical B).comap φ :=
  nilradical_eq_comap φ (by
    rw [RingHom.ker_eq_comap_bot, Ideal.comap_bot_of_injective φ hφ]; exact bot_le)
private theorem isPrime_nilradical_of_ker_le_nilradical (φ : F)
    (hφ : RingHom.ker φ ≤ nilradical A) (h : (nilradical B).IsPrime) :
    (nilradical A).IsPrime := by
  rw [nilradical_eq_comap φ hφ]; exact h.comap _
theorem isPrime_nilradical_of_injective (φ : F) (hφ : Function.Injective φ)
    (h : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  rw [nilradical_eq_comap_of_injective φ hφ]; exact h.comap _
private theorem map_nilradical_le (φ : F) : (nilradical A).map φ ≤ nilradical B := by
  rw [nilradical, nilradical]
  exact le_trans (Ideal.map_radical_le (f := φ)) (Ideal.radical_mono (by simp))
end Nilradical
section TensorMap
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
theorem injective_tensorProduct_map_id {E L : Type*} [CommRing E] [Algebra k E]
    [CommRing L] [Algebra k L] (f : E →ₐ[k] L) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) f) := by
  have h : Function.Injective (TensorProduct.map (LinearMap.id : R →ₗ[k] R) f.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat' _ _ Function.injective_id hf
  intro x y hxy
  refine h (a₁ := x) (a₂ := y) ?_
  simpa [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] using hxy
variable {K : Type*} [Field K] [Algebra k K]
private theorem range_tensorProduct_map_val_mono {E₁ E₂ : IntermediateField k K} (h : E₁ ≤ E₂) :
    (Algebra.TensorProduct.map (AlgHom.id k R) E₁.val).range ≤
      (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).range := by
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).comp
      (Algebra.TensorProduct.map (AlgHom.id k R) (IntermediateField.inclusion h)) =
      Algebra.TensorProduct.map (AlgHom.id k R) E₁.val := by
    rw [← Algebra.TensorProduct.map_comp]; rfl
  rw [← hcomp]
  exact AlgHom.range_comp_le_range _ _
private theorem exists_finiteDimensional_mem_range [Algebra.IsAlgebraic k K] (x : R ⊗[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      x ∈ (Algebra.TensorProduct.map (AlgHom.id k R) E.val).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, zero_mem _⟩
  | tmul r a =>
      exact ⟨IntermediateField.adjoin k {a},
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
        ⟨r ⊗ₜ ⟨a, IntermediateField.subset_adjoin k _ rfl⟩, by simp⟩⟩
  | add x y hx hy =>
      obtain ⟨E₁, h₁, hx⟩ := hx
      obtain ⟨E₂, h₂, hy⟩ := hy
      exact ⟨E₁ ⊔ E₂, IntermediateField.finiteDimensional_sup E₁ E₂,
        add_mem (range_tensorProduct_map_val_mono le_sup_left hx)
          (range_tensorProduct_map_val_mono le_sup_right hy)⟩
private theorem isPrime_nilradical_tensorProduct_of_forall_finiteDimensional
    [Algebra.IsAlgebraic k K]
    (h : ∀ E : IntermediateField k K, FiniteDimensional k E → (nilradical (R ⊗[k] E)).IsPrime) :
    (nilradical (R ⊗[k] K)).IsPrime := by
  have key : ∀ E : IntermediateField k K, nilradical (R ⊗[k] E) =
      (nilradical (R ⊗[k] K)).comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val) := fun E =>
    nilradical_eq_comap_of_injective _
      (injective_tensorProduct_map_id E.val E.val.toRingHom.injective)
  refine Ideal.isPrime_iff.2 ⟨fun htop => (h ⊥ inferInstance).ne_top ?_, fun {x y} hxy => ?_⟩
  · rw [key ⊥, htop, Ideal.comap_top]
  · obtain ⟨E₁, h₁, hx⟩ := exists_finiteDimensional_mem_range (R := R) x
    obtain ⟨E₂, h₂, hy⟩ := exists_finiteDimensional_mem_range (R := R) y
    obtain ⟨E, hE₁, hE₂, hfd⟩ :
        ∃ E : IntermediateField k K, E₁ ≤ E ∧ E₂ ≤ E ∧ FiniteDimensional k E :=
      ⟨E₁ ⊔ E₂, le_sup_left, le_sup_right, IntermediateField.finiteDimensional_sup E₁ E₂⟩
    have hprime := h E hfd
    rw [key E] at hprime
    obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₁ hx)
    obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₂ hy)
    have hab : a * b ∈ Ideal.comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val)
        (nilradical (R ⊗[k] K)) := by
      rw [Ideal.mem_comap, map_mul, ha, hb]; exact hxy
    rcases hprime.mem_or_mem hab with hm | hm
    · exact Or.inl (by rw [← ha]; exact Ideal.mem_comap.1 hm)
    · exact Or.inr (by rw [← hb]; exact Ideal.mem_comap.1 hm)
end TensorMap
private theorem isPrime_nilradical_tensorProduct_of_isSepClosed (K : Type*) [Field K]
    [IsSepClosed K] (A B : Type*) [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : (nilradical A).IsPrime) (hB : (nilradical B).IsPrime) :
    (nilradical (A ⊗[K] B)).IsPrime := by
  have hAd : IsDomain (A ⧸ nilradical A) := Ideal.Quotient.isDomain _
  have hBd : IsDomain (B ⧸ nilradical B) := Ideal.Quotient.isDomain _
  refine isPrime_nilradical_of_ker_le_nilradical
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (nilradical A))
      (Ideal.Quotient.mkₐ K (nilradical B))) ?_ ?_
  · rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective K _)
      (Ideal.Quotient.mkₐ_surjective K _), ← RingHom.ker_coe_toRingHom,
      ← RingHom.ker_coe_toRingHom (Ideal.Quotient.mkₐ K (nilradical B)),
      Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
    exact sup_le (map_nilradical_le _) (map_nilradical_le _)
  · have hF : (nilradical ((A ⧸ nilradical A) ⊗[K]
        FractionRing (B ⧸ nilradical B))).IsPrime := by
      rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      exact geomPure_baseChange_irreducible K (A ⧸ nilradical A)
        (FractionRing (B ⧸ nilradical B))
        (IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _)
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := A ⧸ nilradical A)
        (IsScalarTower.toAlgHom K (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)))
        (IsFractionRing.injective _ _)) hF
private theorem isPrime_nilradical_tensorProduct_of_isSepClosed_extension {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] (ksep : Type*) [Field ksep] [Algebra k ksep] [IsSepClosed ksep]
    (k' : Type*) [Field k'] [Algebra k k'] (h : (nilradical (R ⊗[k] ksep)).IsPrime) :
    (nilradical (R ⊗[k] k')).IsPrime := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ksep ⊗[k] k')
  have hF : (nilradical ((ksep ⊗[k] k') ⧸ m)).IsPrime := by
    rw [nilradical_eq_bot_iff.2 inferInstance]; exact Ideal.isPrime_bot
  have hR : (nilradical (ksep ⊗[k] R)).IsPrime :=
    isPrime_nilradical_of_injective (Algebra.TensorProduct.comm k ksep R) (AlgEquiv.injective _) h
  have hRF : (nilradical (R ⊗[k] ((ksep ⊗[k] k') ⧸ m))).IsPrime :=
    isPrime_nilradical_of_injective
      (((Algebra.TensorProduct.cancelBaseChange k ksep ksep ((ksep ⊗[k] k') ⧸ m)
            R).toRingEquiv.trans
          (Algebra.TensorProduct.comm k ((ksep ⊗[k] k') ⧸ m) R).toRingEquiv).symm)
      (RingEquiv.injective _)
      (isPrime_nilradical_tensorProduct_of_isSepClosed ksep _ _ hF hR)
  exact isPrime_nilradical_of_injective _
    (injective_tensorProduct_map_id (R := R)
      ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight)
      (RingHom.injective _)) hRF
theorem solution (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] (ksep kbar : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar] :
    List.TFAE
      [∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] ksep)),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] kbar)),
        GeometricallyIrreducible (Spec.map (ofHom (algebraMap k R)))] := by
  have : IsSepClosed ksep := IsSepClosure.sep_closed k
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k ksep := Algebra.IsIntegral.isAlgebraic
  tfae_have 1 → 2 := fun h k' _ _ _ _ => h k'
  tfae_have 2 → 3 := by
    intro h2
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact isPrime_nilradical_tensorProduct_of_forall_finiteDimensional (R := R) fun E _ =>
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 (h2 E)
  tfae_have 3 → 1 := by
    intro h3 k' _ _
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h3 ⊢
    exact isPrime_nilradical_tensorProduct_of_isSepClosed_extension ksep k' h3
  tfae_have 1 → 4 := fun h => h kbar
  tfae_have 4 → 3 := by
    intro h4
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h4 ⊢
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := R) (IsAlgClosed.lift : ksep →ₐ[k] kbar)
        (RingHom.injective _)) h4
  tfae_have 1 ↔ 5 :=
    (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k R).symm
  tfae_finish
end Stacks.Irreducibility.SeparableCriteria
open AlgebraicGeometry CommRingCat TensorProduct
theorem AlgebraicGeometry.geometricallyIrreducible_tfae (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] (ksep kbar : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar] :
    List.TFAE
      [∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] ksep)),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] kbar)),
        GeometricallyIrreducible (Spec.map (ofHom (algebraMap k R)))] :=
    by apply Stacks.Irreducibility.SeparableCriteria.solution
namespace Stacks.Irreducibility.SepClosedField
end Stacks.Irreducibility.SepClosedField
end
end PortModule6
section PortModule7
section
universe u
section
namespace Stacks.Irreducibility.RationalFunctions
open AlgebraicGeometry CommRingCat Polynomial RatFunc TensorProduct
attribute [local instance] Polynomial.algebra
section Nilradical
variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
private theorem isPrime_nilradical_congr (e : A ≃+* B) :
    (nilradical A).IsPrime ↔ (nilradical B).IsPrime :=
  ⟨SeparableCriteria.isPrime_nilradical_of_injective e.symm e.symm.injective,
    SeparableCriteria.isPrime_nilradical_of_injective e e.injective⟩
private theorem disjoint_nonZeroDivisors_nilradical (h : (nilradical A).IsPrime) :
    Disjoint (nonZeroDivisors A : Set A) (nilradical A) := by
  refine Set.disjoint_left.mpr fun {a} ha hnil ↦ h.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  obtain ⟨n, hn⟩ := mem_nilradical.mp hnil
  have h1 : (1 : A) = 0 := (mem_nonZeroDivisors_iff.mp (hn ▸ pow_mem ha n)).2 1 (mul_zero 1)
  exact mem_nilradical.mpr ⟨1, by rw [pow_one, h1]⟩
private theorem isPrime_nilradical_iff_of_isLocalization [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (hM : M ≤ nonZeroDivisors A) :
    (nilradical A).IsPrime ↔ (nilradical B).IsPrime := by
  rw [IsLocalization.isPrime_iff_isPrime_disjoint M B, Ideal.under_def,
    ← SeparableCriteria.nilradical_eq_comap_of_injective (algebraMap A B)
      (IsLocalization.injective B hM)]
  exact (and_iff_left_of_imp fun h ↦
    (disjoint_nonZeroDivisors_nilradical h).mono_left fun _ hx ↦ hM hx).symm
end Nilradical
section Flat
private theorem algebraMapSubmonoid_nonZeroDivisors_le {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    Algebra.algebraMapSubmonoid S (nonZeroDivisors R) ≤ nonZeroDivisors S := by
  rintro _ ⟨p, hp, rfl⟩
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hp).right_eq_zero_of_smul
      (by rw [Algebra.smul_def]; simpa [mul_comm] using hx)
end Flat
section RatFunc
private noncomputable def tensorProductPolynomialRingEquiv (k K Ω : Type u) [Field k] [Field K]
    [Algebra k K] [CommRing Ω] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω] :
    K[X] ⊗[k[X]] Ω ≃+* K ⊗[k] Ω :=
  (((Algebra.TensorProduct.comm k[X] K[X] Ω).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.IsPushout.equiv k k[X] K K[X]).symm).trans
          (Algebra.TensorProduct.cancelBaseChange k k[X] k[X] Ω K))).toRingEquiv).trans
    (Algebra.TensorProduct.comm k Ω K).toRingEquiv
set_option backward.isDefEq.respectTransparency true in
set_option diagnostics true in
set_option maxHeartbeats 1000000 in
private theorem isPrime_nilradical_tensorProduct_ratFunc_iff (k K Ω : Type u) [Field k] [Field K]
    [Algebra k K] [Field Ω] [Algebra k Ω] [Algebra k⟮X⟯ Ω] [IsScalarTower k k⟮X⟯ Ω] :
    (nilradical (K ⊗[k] Ω)).IsPrime ↔ (nilradical (K⟮X⟯ ⊗[k⟮X⟯] Ω)).IsPrime := by
  let _ : Algebra k[X] Ω := ((algebraMap k⟮X⟯ Ω).comp (algebraMap k[X] k⟮X⟯)).toAlgebra
  have _ : IsScalarTower k[X] k⟮X⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k k[X] Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra]
    simp [IsScalarTower.algebraMap_apply k k⟮X⟯ Ω]
  have hflatBase : Module.Flat k[X] k⟮X⟯ :=
    IsLocalization.flat k⟮X⟯ (nonZeroDivisors k[X])
  have hflatΩ : Module.Flat k⟮X⟯ Ω := inferInstance
  have _ : Module.Flat k[X] Ω := Module.Flat.trans k[X] k⟮X⟯ Ω
  let A := K[X] ⊗[k[X]] Ω
  let B := A ⊗[K[X]] K⟮X⟯
  let C := K⟮X⟯ ⊗[k[X]] Ω
  let D := K⟮X⟯ ⊗[k⟮X⟯] Ω
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid A (nonZeroDivisors K[X])) B :=
    IsLocalization.tensor K⟮X⟯ (nonZeroDivisors K[X])
  have hregular : Algebra.algebraMapSubmonoid A
      (nonZeroDivisors K[X]) ≤ nonZeroDivisors A :=
    algebraMapSubmonoid_nonZeroDivisors_le (R := K[X]) (S := A)
  let e0 : A ≃+* K ⊗[k] Ω := tensorProductPolynomialRingEquiv k K Ω
  let e1 : B ≃+* C :=
    (Algebra.TensorProduct.comm K[X] A K⟮X⟯).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k[X] K[X] K⟮X⟯ K⟮X⟯ Ω).toRingEquiv
  let e2 : D ≃+* C :=
    (IsLocalization.algebraTensorEquiv (nonZeroDivisors k[X]) k⟮X⟯ K⟮X⟯ Ω).toRingEquiv
  have h0 : (nilradical A).IsPrime ↔ (nilradical (K ⊗[k] Ω)).IsPrime :=
    isPrime_nilradical_congr (A := A) (B := K ⊗[k] Ω) e0
  have h1 : (nilradical A).IsPrime ↔ (nilradical B).IsPrime :=
    isPrime_nilradical_iff_of_isLocalization (A := A) (B := B)
      (Algebra.algebraMapSubmonoid A (nonZeroDivisors K[X])) hregular
  have h2 : (nilradical B).IsPrime ↔ (nilradical C).IsPrime :=
    isPrime_nilradical_congr (A := B) (B := C) e1
  have h3 : (nilradical D).IsPrime ↔ (nilradical C).IsPrime :=
    isPrime_nilradical_congr (A := D) (B := C) e2
  exact h0.symm.trans (h1.trans (h2.trans h3.symm))
end RatFunc
private theorem geometricallyIrreducible_of_isPrime_nilradical (k K Ω : Type u) [Field k]
    [Field K] [Algebra k K] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (h : (nilradical (K ⊗[k] Ω)).IsPrime) :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) := by
  refine ((AlgebraicGeometry.geometricallyIrreducible_tfae k K (SeparableClosure k)
    (AlgebraicClosure k)).out 3 4).mp ?_
  have g : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  exact SeparableCriteria.isPrime_nilradical_of_injective
    (Algebra.TensorProduct.map (AlgHom.id k K) g)
    (SeparableCriteria.injective_tensorProduct_map_id g g.toRingHom.injective) h
theorem solution (k K : Type u) [Field k] [Field K] [Algebra k K] :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) ↔
      GeometricallyIrreducible (Spec.map (ofHom (algebraMap k⟮X⟯ K⟮X⟯))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k⟮X⟯ K⟮X⟯).mpr fun Ω _ _ ↦ ?_
    let _ : Algebra k Ω := ((algebraMap k⟮X⟯ Ω).comp (algebraMap k k⟮X⟯)).toAlgebra
    have _ : IsScalarTower k k⟮X⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical,
      ← isPrime_nilradical_tensorProduct_ratFunc_iff k K Ω,
      ← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k K).mp h Ω
  · exact geometricallyIrreducible_of_isPrime_nilradical k K (AlgebraicClosure k⟮X⟯)
      ((isPrime_nilradical_tensorProduct_ratFunc_iff k K (AlgebraicClosure k⟮X⟯)).mpr
        (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
          ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
            k⟮X⟯ K⟮X⟯).mp h (AlgebraicClosure k⟮X⟯))))
end Stacks.Irreducibility.RationalFunctions
section
open AlgebraicGeometry CommRingCat RatFunc
attribute [local instance] Polynomial.algebra
theorem AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) ↔
      GeometricallyIrreducible (Spec.map (ofHom (algebraMap k⟮X⟯ K⟮X⟯))) :=
  Stacks.Irreducibility.RationalFunctions.solution k K
namespace Stacks.Irreducibility.AdjoinTranscendental
open AlgebraicGeometry CategoryTheory CommRingCat IntermediateField
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra
noncomputable section
private theorem prop_specMap_ofHom_of_ringEquiv {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {f : A →+* B}
    {f' : A' →+* B'} (α : A ≃+* A') (β : B ≃+* B') (hcomm : ∀ a, f' (α a) = β (f a))
    (h : P (Spec.map (ofHom f))) : P (Spec.map (ofHom f')) := by
  have hβ : IsIso (ofHom (β.symm : B' →+* B)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr β.symm.bijective
  have hα : IsIso (ofHom (α.symm : A' →+* A)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr α.symm.bijective
  have key : ofHom (α.symm : A' →+* A) ≫ ofHom f = ofHom f' ≫ ofHom (β.symm : B' →+* B) := by
    ext a
    have h₂ := hcomm (α.symm a)
    rw [α.apply_symm_apply] at h₂
    simp [h₂]
  have e : Arrow.mk (Spec.map (ofHom f)) ≅ Arrow.mk (Spec.map (ofHom f')) :=
    Arrow.isoMk (asIso (Spec.map (ofHom (β.symm : B' →+* B))))
      (asIso (Spec.map (ofHom (α.symm : A' →+* A))))
      (by simpa only [Arrow.mk_hom, asIso_hom, ← Spec.map_comp]
        using congrArg Spec.map key.symm)
  exact (P.arrow_mk_iso_iff e).mp h
private theorem RatFunc.ringHom_ext {k P : Type*} [Field k] [CommRing P]
    {φ ψ : RatFunc k →+* P} (hC : ∀ a : k, φ (RatFunc.C a) = ψ (RatFunc.C a))
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ :=
  IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    (Polynomial.ringHom_ext (by simpa using hC) (by simpa using hX))
private theorem RatFunc.coe_algEquivOfTranscendental_C {k E : Type*} [Field k] [Field E]
    [Algebra k E] {y : E} (hy : Transcendental k y) (a : k) :
    ((RatFunc.algEquivOfTranscendental y hy (RatFunc.C a) : ↥k⟮y⟯) : E) = algebraMap k E a := by
  rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  simp
private def IntermediateField.ringEquivOfMemIff {F F' E : Type*} [Field F] [Field F'] [Field E]
    [Algebra F E] [Algebra F' E] (S : IntermediateField F E) (T : IntermediateField F' E)
    (h : ∀ y : E, y ∈ S ↔ y ∈ T) : ↥S ≃+* ↥T where
  toFun z := ⟨z.1, (h z.1).1 z.2⟩
  invFun z := ⟨z.1, (h z.1).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
private theorem IntermediateField.coe_ringEquivOfMemIff {F F' E : Type*} [Field F] [Field F']
    [Field E] [Algebra F E] [Algebra F' E] (S : IntermediateField F E)
    (T : IntermediateField F' E) (h : ∀ y : E, y ∈ S ↔ y ∈ T) (z : ↥S) :
    ((IntermediateField.ringEquivOfMemIff S T h z : ↥T) : E) = (z : E) :=
  rfl
attribute [local simp] IntermediateField.coe_ringEquivOfMemIff
section RatFuncMap
variable {M L : Type u} [Field M] [Field L] [Algebra M L]
private theorem algebraMap_ratFunc_algebraMap (p : M[X]) :
    algebraMap (RatFunc M) (RatFunc L) (algebraMap M[X] (RatFunc M) p)
      = algebraMap L[X] (RatFunc L) (p.map (algebraMap M L)) := by
  rw [← IsScalarTower.algebraMap_apply M[X] (RatFunc M) (RatFunc L),
    IsScalarTower.algebraMap_apply M[X] L[X] (RatFunc L)]
  simp [RingHom.algebraMap_toAlgebra]
private theorem algebraMap_ratFunc_C (a : M) :
    algebraMap (RatFunc M) (RatFunc L) (RatFunc.C a) = RatFunc.C (algebraMap M L a) := by
  rw [← RatFunc.algebraMap_C, algebraMap_ratFunc_algebraMap]
  simp
private theorem algebraMap_ratFunc_X :
    algebraMap (RatFunc M) (RatFunc L) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, algebraMap_ratFunc_algebraMap]
  simp
end RatFuncMap
section Tower
variable {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
  [IsScalarTower M L K] {x : K}
private theorem mem_adjoin_range_algebraMap_iff (y : K) :
    y ∈ (L⟮x⟯ : IntermediateField L K) ↔ y ∈ adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)) := by
  have h1 : (adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))).restrictScalars M
      = adjoin M ({x} ∪ Set.range (algebraMap L K)) := by
    rw [← adjoin_adjoin_left]
  have h2 : (L⟮x⟯ : IntermediateField L K).restrictScalars M
      = adjoin M ({x} ∪ Set.range (algebraMap L K)) := by
    have hi : algebraMap L K
        = (algebraMap ↥(IsScalarTower.toAlgHom M L K).fieldRange K)
          ∘ (AlgHom.equivFieldRange (IsScalarTower.toAlgHom M L K)) := rfl
    rw [restrictScalars_adjoin_of_algEquiv (AlgHom.equivFieldRange
      (IsScalarTower.toAlgHom M L K)) hi, restrictScalars_adjoin, AlgHom.coe_fieldRange,
      Set.union_comm]
    rfl
  rw [← mem_restrictScalars (K := M) (E := (L⟮x⟯ : IntermediateField L K)),
    ← mem_restrictScalars (K := M) (E := adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))), h1, h2]
private theorem algebraMap_algEquivOfTranscendental_comm (hxM : Transcendental M x)
    (hx : Transcendental L x) (u : RatFunc M) :
    algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))
        (RatFunc.algEquivOfTranscendental x hxM u)
      = (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
          (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
            mem_adjoin_range_algebraMap_iff)
          (algebraMap (RatFunc M) (RatFunc L) u) := by
  refine FaithfulSMul.algebraMap_injective _ K (RingHom.congr_fun (RatFunc.ringHom_ext
    (φ := (algebraMap ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))) K).comp
      ((algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))).comp
        (RatFunc.algEquivOfTranscendental x hxM).toRingEquiv.toRingHom))
    (ψ := (algebraMap ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))) K).comp
      (((RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
        (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
          mem_adjoin_range_algebraMap_iff)).toRingHom.comp
        (algebraMap (RatFunc M) (RatFunc L)))) (fun a ↦ ?_) ?_) u)
  · simp [algebraMap_ratFunc_C, RatFunc.coe_algEquivOfTranscendental_C,
      IsScalarTower.algebraMap_apply M L K]
  · simp [algebraMap_ratFunc_X]
end Tower
theorem solution
    {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
    [IsScalarTower M L K]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap M L)))]
    {x : K} (hx : Transcendental L x) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom
      (algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))))) := by
  have hxM : Transcendental M x := hx.of_tower_top M
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact prop_specMap_ofHom_of_ringEquiv _ (RatFunc.algEquivOfTranscendental x hxM).toRingEquiv
    ((RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
      (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
        mem_adjoin_range_algebraMap_iff))
    (algebraMap_algEquivOfTranscendental_comm hxM hx)
    ((AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc M L).mp ‹_›)
end
end Stacks.Irreducibility.AdjoinTranscendental
section
open AlgebraicGeometry IntermediateField
theorem AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental
    {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
    [IsScalarTower M L K]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap M L)))]
    {x : K} (hx : Transcendental L x) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom
      (algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))))) :=
  Stacks.Irreducibility.AdjoinTranscendental.solution hx
end
end
end
end
end PortModule7
section PortModule8
section
universe u v w w₁ w₂
open scoped TensorProduct
theorem tensorProduct_map_subalgebra_val_injective
    (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S]
    (k' : Type w) [Field k'] [Algebra k k'] (S' : Subalgebra k S) :
    Function.Injective (Algebra.TensorProduct.map S'.val (AlgHom.id k k')) := by
  have heq : ((Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toLinearMap
        : (S' ⊗[k] k') →ₗ[k] (S ⊗[k] k'))
      = LinearMap.rTensor k' S'.val.toLinearMap := by
    ext x y
    simp [LinearMap.rTensor_tmul]
  show Function.Injective (Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toLinearMap
  rw [heq]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
theorem irreducibleSpace_of_denseRange {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace X] {g : X → Y}
    (hg : Continuous g) (hd : DenseRange g) : IrreducibleSpace Y := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (closure (g '' Set.univ)) :=
    (((irreducibleSpace_def X).mp ‹_›).image g hg.continuousOn).closure
  rwa [Set.image_univ, hd.closure_range] at h
theorem irreducibleSpace_primeSpectrum_of_injective {R : Type*} [CommRing R]
    {S : Type*} [CommRing S] (g : R →+* S) (hg : Function.Injective g)
    [IrreducibleSpace (PrimeSpectrum S)] :
    IrreducibleSpace (PrimeSpectrum R) := by
  refine irreducibleSpace_of_denseRange (PrimeSpectrum.continuous_comap g)
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr ?_)
  rw [(RingHom.injective_iff_ker_eq_bot g).mp hg]
  exact bot_le
theorem isGeometricallyIrreducible_of_subalgebra
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hS : Algebra.IsGeometricallyIrreducible k S)
    (S' : Subalgebra k S) :
    Algebra.IsGeometricallyIrreducible k S' := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro k' _ _
  have := (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    k S).mp hS k'
  exact irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toRingHom
    (tensorProduct_map_subalgebra_val_injective k S k' S')
section TensorSystem
variable (k : Type u) [Field k] {ι : Type w₁} [Preorder ι]
  (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
  (f : (i j : ι) → i ≤ j → G i →+* G j)
  (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
    f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
  (k' : Type w) [Field k'] [Algebra k k']
variable [IsDirected ι (· ≤ ·)] [Nonempty ι]
  [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
end TensorSystem
end
end PortModule8
section PortModule9
section
universe u
namespace Stacks.Irreducibility.TowerTransitivity
open AlgebraicGeometry CategoryTheory CommRingCat
private theorem specMap_algebraMap_eq_comp (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    Spec.map (ofHom (algebraMap R B)) =
      Spec.map (ofHom (algebraMap A B)) ≫ Spec.map (ofHom (algebraMap R A)) := by
  rw [IsScalarTower.algebraMap_eq R A B, ofHom_comp, Spec.map_comp]
theorem solution (k K S : Type u) [Field k] [Field K] [CommRing S] [Algebra k K]
    [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.IsGeometricallyIrreducible k K] [Algebra.IsGeometricallyIrreducible K S] :
    Algebra.IsGeometricallyIrreducible k S := by
  rw [Algebra.IsGeometricallyIrreducible, specMap_algebraMap_eq_comp k K S]
  exact GeometricallyIrreducible.comp _ _
end Stacks.Irreducibility.TowerTransitivity
section
theorem Algebra.IsGeometricallyIrreducible.trans (k K S : Type u) [Field k] [Field K]
    [CommRing S] [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.IsGeometricallyIrreducible k K] [Algebra.IsGeometricallyIrreducible K S] :
    Algebra.IsGeometricallyIrreducible k S :=
  Stacks.Irreducibility.TowerTransitivity.solution k K S
end
namespace Stacks.Irreducibility.TrivialAlgClosure
open Polynomial TensorProduct
section Polynomials
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
private theorem exists_monic_map_eq_of_monic_of_dvd_map (h : algebraicClosure k K = ⊥) {p : k[X]}
    (hp : p.Monic) {q : K[X]} (hq : q.Monic) (hdvd : q ∣ p.map (algebraMap k K)) :
    ∃ q₀ : k[X], q₀.Monic ∧ q₀.map (algebraMap k K) = q := by
  have hlifts : q ∈ lifts (algebraMap k K) := (lifts_iff_coeff_lifts q).mpr fun n =>
    IntermediateField.mem_bot.mp (h ▸ mem_algebraicClosure_iff.mpr
      (Polynomial.isIntegral_coeff_of_dvd p q hp hq hdvd n).isAlgebraic)
  obtain ⟨q₀, hmap, -, hmonic⟩ := lifts_and_degree_eq_and_monic hlifts hq
  exact ⟨q₀, hmonic, hmap⟩
private theorem irreducible_map_of_algebraicClosure_eq_bot (h : algebraicClosure k K = ⊥)
    {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap k K)) := by
  have hinj := Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
  rw [Polynomial.irreducible_of_monic (hp.map _)
    fun h1 => hirr.ne_one (hinj (by rw [h1, Polynomial.map_one]))]
  intro a b ha hb hab
  obtain ⟨A, hA, hAa⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp ha (Dvd.intro _ hab)
  obtain ⟨B, hB, hBb⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp hb (Dvd.intro_left _ hab)
  have hABp : A * B = p := hinj (by rw [Polynomial.map_mul, hAa, hBb, hab])
  exact ((Polynomial.irreducible_of_monic hp hirr.ne_one).mp hirr A B hA hB hABp).imp
    (fun h1 => by rw [← hAa, h1, Polynomial.map_one])
    (fun h1 => by rw [← hBb, h1, Polynomial.map_one])
end Polynomials
private theorem isDomain_tensorProduct_of_irreducible_map {k K k' : Type*} [Field k] [Field K]
    [Algebra k K] [Field k'] [Algebra k k'] {α : k'} (hα : Algebra.adjoin k {α} = ⊤)
    (hirr : Irreducible ((minpoly k α).map (algebraMap k K))) : IsDomain (K ⊗[k] k') := by
  have : Fact (Irreducible ((minpoly k α).map (algebraMap k K))) := ⟨hirr⟩
  have haeval : aeval ((1 : K) ⊗ₜ[k] α) ((minpoly k α).map (algebraMap k K)) = 0 := by
    rw [aeval_map_algebraMap K, ← Algebra.TensorProduct.includeRight_apply, aeval_algHom_apply,
      minpoly.aeval, map_zero]
  set ψ := AdjoinRoot.liftAlgHom ((minpoly k α).map (algebraMap k K))
    (Algebra.ofId K (K ⊗[k] k')) (1 ⊗ₜ[k] α) (by simpa [aeval_def] using haeval) with hψ
  have hgen : Algebra.adjoin K {(1 : K) ⊗ₜ[k] α} = ⊤ := by
    simpa using Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) {α} hα
  have hsurj : Function.Surjective ψ := (AlgHom.range_eq_top ψ).mp <| top_le_iff.mp <| hgen ▸
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨AdjoinRoot.root _, by simp [hψ]⟩)
  have e : AdjoinRoot ((minpoly k α).map (algebraMap k K)) ≃ₐ[K] K ⊗[k] k' :=
    AlgEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, hsurj⟩
  exact e.symm.toRingEquiv.injective.isDomain
theorem solution (k K : Type u) [Field k] [Field K] [Algebra k K]
    (h : algebraicClosure k K = ⊥) : Algebra.IsGeometricallyIrreducible k K := by
  refine ((AlgebraicGeometry.geometricallyIrreducible_tfae k K (SeparableClosure k)
    (AlgebraicClosure k)).out 1 4).mp ?_
  intro k' _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k k'
  have hint : IsIntegral k α := IsIntegral.of_finite k α
  have : IsDomain (K ⊗[k] k') := isDomain_tensorProduct_of_irreducible_map
    (by rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα,
      IntermediateField.top_toSubalgebra])
    (irreducible_map_of_algebraicClosure_eq_bot h (minpoly.monic hint) (minpoly.irreducible hint))
  infer_instance
end Stacks.Irreducibility.TrivialAlgClosure
theorem Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot (k K : Type u)
    [Field k] [Field K] [Algebra k K] (h : algebraicClosure k K = ⊥) :
    Algebra.IsGeometricallyIrreducible k K :=
  Stacks.Irreducibility.TrivialAlgClosure.solution k K h
namespace Stacks.Irreducibility.TrivialSepClosure
open AlgebraicGeometry CommRingCat
open scoped IntermediateField TensorProduct
theorem irreducibleSpace_primeSpectrum_of_injective {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    (h : IrreducibleSpace (PrimeSpectrum B)) : IrreducibleSpace (PrimeSpectrum A) :=
  PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
    (SeparableCriteria.isPrime_nilradical_of_injective f hf
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp h))
private theorem irreducibleSpace_primeSpectrum_tensorProduct_comm {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (h : IrreducibleSpace (PrimeSpectrum (B ⊗[k] A))) :
    IrreducibleSpace (PrimeSpectrum (A ⊗[k] B)) :=
  irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.comm k A B).toRingHom (AlgEquiv.injective _) h
theorem isGeometricallyIrreducible_of_injective {k A B : Type u} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.IsGeometricallyIrreducible k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : Algebra.IsGeometricallyIrreducible k A := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := F) f.toLinearMap hf
  have heq : ((Algebra.TensorProduct.map f (AlgHom.id k F)).toLinearMap :
      (A ⊗[k] F) →ₗ[k] (B ⊗[k] F)) = LinearMap.rTensor F f.toLinearMap := by
    ext x y; simp
  rw [← heq] at hinj
  exact irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map f (AlgHom.id k F)).toRingHom hinj
    ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k B).mp
      ‹_› F)
private theorem finrank_eq_one_of_irreducibleSpace (k L : Type u) [Field k] [Field L]
    [Algebra k L] [Algebra.IsSeparable k L] [FiniteDimensional k L]
    (h : IrreducibleSpace (PrimeSpectrum (L ⊗[k] AlgebraicClosure k))) :
    Module.finrank k L = 1 := by
  have : Algebra.FormallyEtale k L := .of_isSeparable k L
  have hred : IsReduced (AlgebraicClosure k ⊗[k] L) :=
    Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k) _
  have hirr : IrreducibleSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] L)) :=
    irreducibleSpace_primeSpectrum_tensorProduct_comm _ _ h
  have hbot : (⊥ : Ideal (AlgebraicClosure k ⊗[k] L)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hred]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr
  have : IsDomain (AlgebraicClosure k ⊗[k] L) := .of_bot_isPrime _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := AlgebraicClosure k) (K := AlgebraicClosure k ⊗[k] L)
  rw [← Module.finrank_baseChange (R := AlgebraicClosure k) (S := k) (M' := L)]
  simpa using (AlgEquiv.ofBijective (Algebra.ofId (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] L)) hb).toLinearEquiv.finrank_eq.symm
private theorem isGeometricallyIrreducible_of_isPurelyInseparable (k L : Type u) [Field k]
    [Field L] [Algebra k L] [IsPurelyInseparable k L] :
    Algebra.IsGeometricallyIrreducible k L := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  exact irreducibleSpace_primeSpectrum_tensorProduct_comm _ _
    ((Homeomorph.irreducibleSpace_iff
      ((PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L F).homeomorph _)).mpr
      inferInstance)
private theorem isPurelyInseparable_of_separableClosure_eq_bot {k K : Type u} [Field k] [Field K]
    [Algebra k K] (h : separableClosure k K = ⊥) (L : IntermediateField k K)
    [Algebra.IsAlgebraic k L] : IsPurelyInseparable k ↥L := by
  rw [isPurelyInseparable_iff]
  intro x
  refine ⟨Algebra.IsIntegral.isIntegral x, fun hx => ?_⟩
  have hmem : (x : K) ∈ (⊥ : IntermediateField k K) := by
    rw [← h]
    exact mem_separableClosure_iff.mpr (by rwa [IsSeparable, ← IntermediateField.minpoly_eq])
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨y, Subtype.ext hy⟩
theorem solution (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    separableClosure k K = ⊥ ↔ GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) := by
  constructor
  · intro h
    have := isPurelyInseparable_of_separableClosure_eq_bot h (algebraicClosure k K)
    have h1 : Algebra.IsGeometricallyIrreducible k ↥(algebraicClosure k K) :=
      isGeometricallyIrreducible_of_isPurelyInseparable k _
    have h2 : Algebra.IsGeometricallyIrreducible ↥(algebraicClosure k K) K :=
      Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot _ K
        (algebraicClosure.algebraicClosure_eq_bot k K)
    exact Algebra.IsGeometricallyIrreducible.trans k ↥(algebraicClosure k K) K
  · intro h
    rw [eq_bot_iff, SetLike.le_def]
    intro α hα
    have hsep : IsSeparable k α := mem_separableClosure_iff.mp hα
    have : FiniteDimensional k ↥k⟮α⟯ :=
      IntermediateField.adjoin.finiteDimensional hsep.isIntegral
    have : Algebra.IsSeparable k ↥k⟮α⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k K).mpr hsep
    have : Algebra.IsGeometricallyIrreducible k ↥k⟮α⟯ :=
      isGeometricallyIrreducible_of_injective (B := K) k⟮α⟯.val Subtype.val_injective
    rw [← IntermediateField.adjoin_simple_eq_bot_iff]
    refine IntermediateField.finrank_eq_one_iff.mp
      (finrank_eq_one_of_irreducibleSpace k _ ?_)
    exact (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k ↥k⟮α⟯).mp ‹_› (AlgebraicClosure k)
end Stacks.Irreducibility.TrivialSepClosure
open AlgebraicGeometry CommRingCat
theorem separableClosure.eq_bot_iff_geometricallyIrreducible (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    separableClosure k K = ⊥ ↔ GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) :=
  Stacks.Irreducibility.TrivialSepClosure.solution k K
end
end PortModule9
section PortModule10
section
namespace Algebra
universe u
attribute [local instance] Polynomial.algebra
open scoped RatFunc
private theorem linearCombination_delta_transcendental
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (n : ℕ) (x : Fin n → Ω) (ξ δ : Ω)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec ξ δ))) :
    Transcendental (Algebra.adjoin k (Set.range x ∪ {ξ})) δ := by
  let y : Fin n ⊕ Bool → Ω := Sum.elim x (Bool.rec ξ δ)
  have ht := hind.transcendental_adjoin
    (s := Set.range Sum.inl ∪ {Sum.inr false}) (i := Sum.inr true) (by simp)
  have him : y '' (Set.range Sum.inl ∪ {Sum.inr false}) = Set.range x ∪ {ξ} := by
    ext z; simp [y, eq_comm]
  rwa [him] at ht
private noncomputable def translatePolynomial
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i +
    MvPolynomial.C (algebraMap k K (a * c i)))
private theorem translatePolynomial_comp
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    (translatePolynomial k K n c a).comp
        (translatePolynomial k K n c (-a)) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp [translatePolynomial]
private noncomputable def translatePolynomialEquiv
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K := by
  let f := translatePolynomial k K n c a
  have hleft (z : MvPolynomial (Fin n) K) :
      translatePolynomial k K n c (-a) (translatePolynomial k K n c a z) = z := by
    simpa [neg_neg, AlgHom.comp_apply] using
      congrArg (fun h : MvPolynomial (Fin n) K →ₐ[K] _ => h z)
        (translatePolynomial_comp k K n c (-a))
  have hright (z : MvPolynomial (Fin n) K) :
      translatePolynomial k K n c a (translatePolynomial k K n c (-a) z) = z := by
    simpa [AlgHom.comp_apply] using
      congrArg (fun h : MvPolynomial (Fin n) K →ₐ[K] _ => h z)
        (translatePolynomial_comp k K n c a)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      rw [← hleft x, ← hleft y, h]
    · intro y
      exact ⟨translatePolynomial k K n c (-a) y, hright y⟩
  exact AlgEquiv.ofBijective f hf
private noncomputable def translateFractionRing
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin n) K) :=
  IsFractionRing.algEquivOfAlgEquiv (translatePolynomialEquiv k K n c a)
private noncomputable def translateField
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) : Ω ≃ₐ[K] Ω := by
  let e : FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] Ω :=
    hx.aevalEquivField.trans ((IntermediateField.equivOfEq hgen).trans
      IntermediateField.topEquiv)
  exact e.symm.trans ((translateFractionRing k K n c a).trans e)
private theorem translateField_apply
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) (i : Fin n) :
    translateField k K Ω n x c hgen hx a (x i) =
      x i + algebraMap k Ω (a * c i) := by
  let e : FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] Ω :=
    hx.aevalEquivField.trans ((IntermediateField.equivOfEq hgen).trans
      IntermediateField.topEquiv)
  have he : e (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (MvPolynomial.X i)) = x i := by
    simp [e]
  have he' : e.symm (x i) = algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (MvPolynomial.X i) :=
    e.injective (by simpa using he.symm)
  show e ((translateFractionRing k K n c a) (e.symm (x i))) = _
  rw [he', translateFractionRing, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [translatePolynomialEquiv, e, translatePolynomial]
  simp only [IsScalarTower.algebraMap_apply k K Ω a,
    IsScalarTower.algebraMap_apply k K Ω (c i)]
private theorem translateField_apply_linearCombination
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (g : Fin n → K) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) :
    translateField k K Ω n x c hgen hx a
        (∑ i, algebraMap K Ω (g i) * x i) =
      (∑ i, algebraMap K Ω (g i) * x i) +
        algebraMap k Ω a *
          ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i) := by
  simp_rw [map_sum, map_mul, AlgEquiv.commutes, translateField_apply, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, IsScalarTower.algebraMap_apply k K Ω (c i)]
  ring
private theorem fg_top_of_fg_subfield
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) (hfg : (⊤ : IntermediateField k Ω).FG) :
    (⊤ : IntermediateField L Ω).FG := by
  have : Algebra.EssFiniteType k Ω := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType L Ω := Algebra.EssFiniteType.of_comp k L Ω
  exact IntermediateField.fg_top L Ω
private theorem fg_top_adjoin_variables
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hfg : (⊤ : IntermediateField k K).FG) :
    (⊤ : IntermediateField k Ω).FG := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have hfgΩ : (⊤ : IntermediateField K Ω).FG := by
    rw [← hgen]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)
  have : Algebra.EssFiniteType K Ω := IntermediateField.fg_top_iff.mp hfgΩ
  have : Algebra.EssFiniteType k Ω := Algebra.EssFiniteType.comp k K Ω
  exact IntermediateField.fg_top k Ω
private theorem mem_range_of_isSeparable
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (h : Algebra.IsGeometricallyIrreducible F E) {z : E} (hz : IsSeparable F z) :
    z ∈ Set.range (algebraMap F E) := by
  have hz' : z ∈ separableClosure F E := hz
  rwa [(separableClosure.eq_bot_iff_geometricallyIrreducible F E).mpr h] at hz'
private theorem comp_symm_eq_of_comp_eq
    {F E F' E' : Type*} [Field F] [Field E] [Field F'] [Field E']
    [Algebra F E] [Algebra F' E']
    (f : F ≃+* F') (g : E ≃+* E')
    (hcomm : (algebraMap F' E').comp f = g.toRingHom.comp (algebraMap F E)) :
    (algebraMap F E).comp f.symm = g.symm.toRingHom.comp (algebraMap F' E') := by
  ext a
  apply g.injective
  simpa using (RingHom.congr_fun hcomm (f.symm a)).symm
private theorem isGeometricallyIrreducible_of_equiv
    {F E F' E' : Type u} [Field F] [Field E] [Field F'] [Field E']
    [Algebra F E] [Algebra F' E']
    (f : F ≃+* F') (g : E ≃+* E')
    (hcomm : (algebraMap F' E').comp f = g.toRingHom.comp (algebraMap F E))
    (h : Algebra.IsGeometricallyIrreducible F E) :
    Algebra.IsGeometricallyIrreducible F' E' := by
  refine (separableClosure.eq_bot_iff_geometricallyIrreducible F' E').mp
    (le_antisymm (fun z hz ↦ ?_) bot_le)
  have hz' := _root_.IsSeparable.of_equiv_equiv f.symm g.symm
    (comp_symm_eq_of_comp_eq f g hcomm) hz
  obtain ⟨a, ha⟩ := mem_range_of_isSeparable h hz'
  exact ⟨f a, by simpa [ha] using RingHom.congr_fun hcomm a⟩
private theorem exists_adjoin_eq_of_isSeparable
    {F E I : Type u} [Field F] [Field E] [Algebra F E] [Infinite I]
    (hfg : (⊤ : IntermediateField F E).FG)
    (z : I → E) (hz : ∀ i, IsSeparable F (z i)) :
    ∃ i j, i ≠ j ∧ IntermediateField.adjoin F {z i} =
      IntermediateField.adjoin F {z j} := by
  have : Module.Finite F (separableClosure F E) := part2 F E hfg
  have : Finite (IntermediateField F (separableClosure F E)) :=
    Field.finite_intermediateField_of_exists_primitive_element F _
      (Field.exists_primitive_element F _)
  let f (i : I) : IntermediateField F (separableClosure F E) :=
    IntermediateField.adjoin F {⟨z i, hz i⟩}
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨i, j, hne, ?_⟩
  simpa [f, IntermediateField.adjoin_map] using congrArg
    (fun L : IntermediateField F (separableClosure F E) ↦ L.map (separableClosure F E).val) hij
private theorem isSeparable_of_le
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {L M : IntermediateField F E} (hLM : L ≤ M) {z : E}
    (hz : IsSeparable L z) : IsSeparable M z := by
  let : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  have : IsScalarTower L M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hz.tower_top M
set_option backward.isDefEq.respectTransparency true in
set_option diagnostics true in
set_option maxHeartbeats 1000000 in
private theorem mem_adjoin_of_isSeparable_of_transcendental
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) (hL : Algebra.IsGeometricallyIrreducible F L)
    {t z : E} (ht : Transcendental L t)
    (hz : IsSeparable (IntermediateField.adjoin F {t}) z)
    (hzL : z ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap L E))) :
    z ∈ IntermediateField.adjoin F {t} := by
  let A := IntermediateField.adjoin F {t}
  let M := IntermediateField.adjoin A (Set.range (algebraMap L E))
  haveI : Algebra.IsGeometricallyIrreducible F L := hL
  have hM : Algebra.IsGeometricallyIrreducible A M :=
    AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental
      (M := F) (L := L) (K := E) ht
  let z' : M := ⟨z, hzL⟩
  have hz' : IsSeparable A z' := by
    change (minpoly A z').Separable
    rw [IntermediateField.minpoly_eq]
    exact hz
  obtain ⟨a, ha⟩ := mem_range_of_isSeparable (F := A) (E := M) hM hz'
  have ha' : (a : E) = z := congrArg (fun q : M ↦ (q : E)) ha
  exact ha' ▸ a.property
private theorem self_mem_adjoin_adjoin {F E : Type u} [Field F] [Field E] [Algebra F E]
    (t : E) (s : Set E) : t ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t}) s :=
  (IntermediateField.adjoin (IntermediateField.adjoin F {t}) s).algebraMap_mem
    ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
private theorem exists_mem_adjoin_of_separable_family
    {F E I : Type u} [Field F] [Field E] [Algebra F E] [Infinite I]
    (hE : Algebra.IsGeometricallyIrreducible F E)
    (S : IntermediateField F E) (hfg : (⊤ : IntermediateField S E).FG)
    (t z : I → E) (ht : ∀ i, t i ∈ S)
    (hgen : ∀ i j, i ≠ j → IntermediateField.adjoin F {t i, t j} = S)
    (hind : ∀ i j, i ≠ j → Transcendental (IntermediateField.adjoin F {t i}) (t j))
    (hz : ∀ i, IsSeparable (IntermediateField.adjoin F {t i}) (z i)) :
    ∃ j, z j ∈ IntermediateField.adjoin F {t j} := by
  have hzS (i : I) : IsSeparable S (z i) :=
    isSeparable_of_le (IntermediateField.adjoin_simple_le_iff.mpr (ht i)) (hz i)
  obtain ⟨i, j, hij, heq⟩ := exists_adjoin_eq_of_isSeparable hfg z hzS
  let A := IntermediateField.adjoin F {t i}
  let U := IntermediateField.adjoin A {z i}
  let L : IntermediateField F E := U.restrictScalars F
  have hL : Algebra.IsGeometricallyIrreducible F L :=
    isGeometricallyIrreducible_of_subalgebra F E hE L.toSubalgebra
  have : Algebra.IsAlgebraic A U :=
    IntermediateField.isAlgebraic_adjoin_simple (hz i).isIntegral
  have : IsScalarTower A U E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hjU : Transcendental U (t j) :=
    (Algebra.IsAlgebraic.transcendental_iff A U).mp (hind i j hij)
  have hj : Transcendental L (t j) := hjU
  refine ⟨j, mem_adjoin_of_isSeparable_of_transcendental L hL hj (hz j) ?_⟩
  let M := IntermediateField.adjoin (IntermediateField.adjoin F {t j})
    (Set.range (algebraMap L E))
  have hLi : z i ∈ L := IntermediateField.subset_adjoin A {z i} (by simp)
  have hti : t i ∈ L := by
    show algebraMap A E ⟨t i, IntermediateField.mem_adjoin_simple_self F (t i)⟩ ∈ U
    exact U.algebraMap_mem _
  have hLM : L.toSubfield ≤ M.toSubfield := fun a ha ↦
    IntermediateField.subset_adjoin _ _ ⟨⟨a, ha⟩, rfl⟩
  have htj : t j ∈ M := self_mem_adjoin_adjoin (t j) _
  have hSM : S.toSubfield ≤ M.toSubfield := by
    rw [← hgen i j hij]
    apply IntermediateField.adjoin_le_subfield
    · rintro a ⟨b, rfl⟩
      exact hLM (L.algebraMap_mem b)
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hLM hti
      · exact Set.mem_singleton_iff.mp ha ▸ htj
  have hsup : (IntermediateField.adjoin S {z i}).toSubfield ≤ M.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro a ⟨b, rfl⟩
      exact hSM b.property
    · intro a ha
      exact Set.mem_singleton_iff.mp ha ▸ hLM hLi
  apply hsup
  rw [heq]
  exact IntermediateField.mem_adjoin_simple_self S (z j)
private def subfieldRingEquivOfMemIff
    {F F' E E' : Type u} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E']
    (L : IntermediateField F E) (M : IntermediateField F' E')
    (e : E ≃+* E') (he : ∀ z, z ∈ L ↔ e z ∈ M) : L ≃+* M where
  toFun z := ⟨e z, (he z).mp z.property⟩
  invFun z := ⟨e.symm z, (he _).mpr (by simp)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z)
  right_inv z := Subtype.ext (e.apply_symm_apply z)
  map_mul' z w := Subtype.ext (map_mul e (z : E) (w : E))
  map_add' z w := Subtype.ext (map_add e (z : E) (w : E))
private theorem map_adjoin_of_translate
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {ι : Type*} (x : ι → E) (d : ι → F) (e : E ≃ₐ[F] E)
    (he : ∀ i, e (x i) = x i + algebraMap F E (d i)) :
    (IntermediateField.adjoin F (Set.range x)).map e.toAlgHom =
      IntermediateField.adjoin F (Set.range x) := by
  let B := IntermediateField.adjoin F (Set.range x)
  apply le_antisymm
  · rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [AlgEquiv.coe_toAlgHom, he]
    exact B.add_mem (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩) (B.algebraMap_mem _)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hx : e (x i) ∈ B.map e.toAlgHom :=
      ⟨x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩, rfl⟩
    simpa [he] using (B.map e.toAlgHom).sub_mem hx ((B.map e.toAlgHom).algebraMap_mem (d i))
private theorem mem_adjoin_map_iff
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) (t z : E) :
    z ∈ IntermediateField.adjoin B {t} ↔ e z ∈ IntermediateField.adjoin B {e t} := by
  have h : ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom =
      (IntermediateField.adjoin B {e t}).restrictScalars F := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.map_sup, hB,
      IntermediateField.adjoin_map]
    simp
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have : e z ∈ ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom :=
      ⟨z, hz, rfl⟩
    rwa [h] at this
  · obtain ⟨w, hw, hew⟩ :
        e z ∈ ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom := by
      rwa [h]
    exact e.injective hew ▸ hw
private theorem transcendental_map_adjoin
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) {t z : E}
    (hz : Transcendental (IntermediateField.adjoin B {t}) z) :
    Transcendental (IntermediateField.adjoin B {e t}) (e z) := by
  let f := subfieldRingEquivOfMemIff (IntermediateField.adjoin B {t})
    (IntermediateField.adjoin B {e t}) e.toRingEquiv (mem_adjoin_map_iff B e hB t)
  intro ha
  apply hz
  have hc : (algebraMap (IntermediateField.adjoin B {t}) E).comp f.symm =
      e.symm.toRingHom.comp (algebraMap (IntermediateField.adjoin B {e t}) E) := rfl
  simpa using ha.ringHom_of_comp_eq f.symm e.symm f.symm.injective hc
private theorem isSeparable_map_adjoin
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) {t z : E}
    (hz : IsSeparable (IntermediateField.adjoin B {t}) z) :
    IsSeparable (IntermediateField.adjoin B {e t}) (e z) := by
  let f := subfieldRingEquivOfMemIff (IntermediateField.adjoin B {t})
    (IntermediateField.adjoin B {e t}) e.toRingEquiv (mem_adjoin_map_iff B e hB t)
  exact _root_.IsSeparable.of_equiv_equiv f e.toRingEquiv rfl hz
private theorem adjoin_pair_affine
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (x y : E) (a b : F) (hab : a ≠ b) :
    IntermediateField.adjoin F
      {x + algebraMap F E a * y, x + algebraMap F E b * y} =
      IntermediateField.adjoin F {x, y} := by
  let L := IntermediateField.adjoin F {x + algebraMap F E a * y, x + algebraMap F E b * y}
  let M := IntermediateField.adjoin F {x, y}
  have hx : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
  have hy : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
  have ha : x + algebraMap F E a * y ∈ L := IntermediateField.subset_adjoin F _ (by simp)
  have hb : x + algebraMap F E b * y ∈ L := IntermediateField.subset_adjoin F _ (by simp)
  have hn : algebraMap F E b - algebraMap F E a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hab ((algebraMap F E).injective h).symm
  have hyL : y ∈ L := by
    have heq : (x + algebraMap F E b * y - (x + algebraMap F E a * y)) /
        (algebraMap F E b - algebraMap F E a) = y := by
      apply (div_eq_iff hn).mpr
      ring
    rw [← heq]
    exact L.div_mem (L.sub_mem hb ha) (L.sub_mem (L.algebraMap_mem _) (L.algebraMap_mem _))
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl) <;> exact M.add_mem hx (M.mul_mem (M.algebraMap_mem _) hy)
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl)
    · simpa using L.sub_mem ha (L.mul_mem (L.algebraMap_mem a) hyL)
    · exact hyL
private theorem transcendental_add_mul
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {x y : E} (hx : IsAlgebraic F x) (hy : Transcendental F y)
    {a : F} (ha : a ≠ 0) : Transcendental F (x + algebraMap F E a * y) := by
  intro h
  apply hy
  have h' := (h.sub hx).mul (isAlgebraic_algebraMap (R := F) a⁻¹)
  have hn : algebraMap F E a ≠ 0 := (map_ne_zero (algebraMap F E)).mpr ha
  have heq : (x + algebraMap F E a * y - x) / algebraMap F E a = y := by
    apply (div_eq_iff hn).mpr
    ring
  rwa [map_inv₀, ← div_eq_mul_inv, heq] at h'
private theorem isGeometricallyIrreducible_adjoin_of_translations
    {k E : Type u} [Field k] [Field E] [Algebra k E] [Infinite k]
    (B : IntermediateField k E)
    (hE : Algebra.IsGeometricallyIrreducible B E)
    (hfg : (⊤ : IntermediateField B E).FG)
    (ξ δ : E) (htrans : Transcendental (IntermediateField.adjoin B {ξ}) δ)
    (σ : k → E ≃ₐ[k] E)
    (hB : ∀ a, B.map (σ a).toAlgHom = B)
    (hξ : ∀ a, σ a ξ = ξ + algebraMap k E a * δ)
    (hδ : ∀ a, σ a δ = δ) :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin B {ξ}) E := by
  refine (separableClosure.eq_bot_iff_geometricallyIrreducible _ E).mp
    (le_antisymm (fun θ hθ ↦ ?_) bot_le)
  let t (a : k) : E := ξ + algebraMap k E a * δ
  let S := IntermediateField.adjoin B {ξ, δ}
  have ht (a : k) : t a ∈ S := by
    apply S.add_mem (IntermediateField.subset_adjoin B _ (by simp))
    apply S.mul_mem _ (IntermediateField.subset_adjoin B _ (by simp))
    exact S.algebraMap_mem (algebraMap k B a)
  have hgen (a b : k) (hab : a ≠ b) : IntermediateField.adjoin B {t a, t b} = S := by
    simpa only [t, ← IsScalarTower.algebraMap_apply k B E] using
      adjoin_pair_affine (F := B) ξ δ (algebraMap k B a) (algebraMap k B b)
        fun h ↦ hab ((algebraMap k B).injective h)
  have hind (a b : k) (hab : a ≠ b) :
      Transcendental (IntermediateField.adjoin B {t a}) (t b) := by
    have hδa : Transcendental (IntermediateField.adjoin B {t a}) δ := by
      have h := transcendental_map_adjoin B (σ a) (hB a) htrans
      rwa [hξ a, hδ a] at h
    let A := IntermediateField.adjoin B {t a}
    have : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq fun r ↦
      IsScalarTower.algebraMap_apply k B E r
    have hx : IsAlgebraic A (t a) :=
      isAlgebraic_algebraMap (R := A)
        ⟨t a, IntermediateField.mem_adjoin_simple_self B (t a)⟩
    have h := transcendental_add_mul hx hδa
      (a := algebraMap k A (b - a)) ((map_ne_zero (algebraMap k A)).mpr (sub_ne_zero.mpr hab.symm))
    have heq : t a + algebraMap A E (algebraMap k A (b - a)) * δ = t b := by
      rw [← IsScalarTower.algebraMap_apply k A E]
      dsimp [t]
      rw [map_sub]
      ring
    rwa [heq] at h
  have hz (a : k) : IsSeparable (IntermediateField.adjoin B {t a}) (σ a θ) := by
    have h := isSeparable_map_adjoin B (σ a) (hB a) hθ
    rwa [hξ a] at h
  obtain ⟨a, ha⟩ := exists_mem_adjoin_of_separable_family hE S
    (fg_top_of_fg_subfield B E S hfg) t (fun a ↦ σ a θ) ht hgen hind hz
  have hmem : θ ∈ IntermediateField.adjoin B {ξ} :=
    (mem_adjoin_map_iff B (σ a) (hB a) ξ θ).mpr (by simpa only [hξ a, t] using ha)
  exact ⟨⟨θ, hmem⟩, rfl⟩
private theorem isGeometricallyIrreducible_linearCombination_of_infinite
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Infinite k]
    (n : ℕ) (x : Fin n → Ω) (g : Fin n → K)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x)
    (hE : Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin k (Set.range x)) Ω)
    (hfg : (⊤ : IntermediateField k K).FG) (c : Fin n → k)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec (∑ i, algebraMap K Ω (g i) * x i)
        (∑ i, algebraMap K Ω (algebraMap k K (c i) * g i))))) :
    Algebra.IsGeometricallyIrreducible
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K Ω (g i) * x i})) Ω := by
  let B := IntermediateField.adjoin k (Set.range x)
  let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
  let δ : Ω := ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i)
  have htrans : Transcendental (IntermediateField.adjoin B {ξ}) δ := by
    show Transcendental ((IntermediateField.adjoin B {ξ}).restrictScalars k) δ
    rw [IntermediateField.adjoin_adjoin_left]
    exact IntermediateField.transcendental_adjoin_iff.mpr
      (linearCombination_delta_transcendental k Ω n x ξ δ hind)
  let σ (a : k) : Ω ≃ₐ[k] Ω := (translateField k K Ω n x c hgen hx a).restrictScalars k
  have hB (a : k) : B.map (σ a).toAlgHom = B :=
    map_adjoin_of_translate x (fun i ↦ a * c i) (σ a)
      (translateField_apply k K Ω n x c hgen hx a)
  have hξ (a : k) : σ a ξ = ξ + algebraMap k Ω a * δ :=
    translateField_apply_linearCombination k K Ω n x g c hgen hx a
  have hδ (a : k) : σ a δ = δ := by
    dsimp [σ, δ]
    simp only [map_sum, AlgEquiv.commutes]
  have h := isGeometricallyIrreducible_adjoin_of_translations B hE
    (fg_top_of_fg_subfield k Ω B (fg_top_adjoin_variables k K Ω n x hgen hfg))
    ξ δ htrans σ hB hξ hδ
  change Algebra.IsGeometricallyIrreducible
    ((IntermediateField.adjoin B {ξ}).restrictScalars k) Ω at h
  rwa [IntermediateField.adjoin_adjoin_left] at h
private theorem adjoin_base_le
    (F K E : Type u) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (s : Set E) : (IntermediateField.adjoin F s).toSubfield ≤
      (IntermediateField.adjoin K s).toSubfield := by
  apply IntermediateField.adjoin_le_subfield
  · rintro z ⟨a, rfl⟩
    rw [IsScalarTower.algebraMap_apply F K E]
    exact IntermediateField.algebraMap_mem _ _
  · exact IntermediateField.subset_adjoin K s
private theorem mem_adjoin_range_iff
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (t z : E) : z ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap K E)) ↔ z ∈ IntermediateField.adjoin K {t} := by
  let A := IntermediateField.adjoin F {t}
  let D := IntermediateField.adjoin A (Set.range (algebraMap K E))
  let C := IntermediateField.adjoin K {t}
  constructor
  · apply IntermediateField.adjoin_le_subfield
    · rintro z ⟨a, rfl⟩
      exact adjoin_base_le F K E {t} a.property
    · exact C.set_range_subset
  · apply IntermediateField.adjoin_le_subfield
    · exact IntermediateField.subset_adjoin A _
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact self_mem_adjoin_adjoin t _
private theorem isGeometricallyIrreducible_adjoin_transcendental
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hK : Algebra.IsGeometricallyIrreducible F K) {t : E} (ht : Transcendental K t)
    [Algebra (IntermediateField.adjoin F {t}) (IntermediateField.adjoin K {t})]
    [IsScalarTower (IntermediateField.adjoin F {t}) (IntermediateField.adjoin K {t}) E] :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F {t})
      (IntermediateField.adjoin K {t}) := by
  let A := IntermediateField.adjoin F {t}
  let D := IntermediateField.adjoin A (Set.range (algebraMap K E))
  let C := IntermediateField.adjoin K {t}
  let e : D ≃+* C := subfieldRingEquivOfMemIff D C (RingEquiv.refl E)
    (mem_adjoin_range_iff t)
  have hD : Algebra.IsGeometricallyIrreducible A D :=
    AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental ht
  exact isGeometricallyIrreducible_of_equiv (RingEquiv.refl A) e
    (RingHom.ext fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A C E a).symm) hD
private theorem isGeometricallyIrreducible_of_equiv_overfield
    {F K F' K' E : Type u} [Field F] [Field K] [Field F'] [Field K'] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [Algebra F' K'] [Algebra F' E] [Algebra K' E] [IsScalarTower F' K' E]
    (eF : F ≃+* F') (eK : K ≃+* K')
    (heF : ∀ a, algebraMap F' E (eF a) = algebraMap F E a)
    (heK : ∀ a, algebraMap K' E (eK a) = algebraMap K E a)
    (h : Algebra.IsGeometricallyIrreducible F K) :
    Algebra.IsGeometricallyIrreducible F' K' := by
  apply isGeometricallyIrreducible_of_equiv eF eK _ h
  ext a
  apply (algebraMap K' E).injective
  show algebraMap K' E (algebraMap F' K' (eF a)) =
    algebraMap K' E (eK (algebraMap F K a))
  rw [← IsScalarTower.algebraMap_apply F' K' E, heF, heK,
    ← IsScalarTower.algebraMap_apply F K E]
private theorem isGeometricallyIrreducible_adjoin_of_restrictScalars_eq
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F E] [Algebra K E]
    (B : IntermediateField F E) (C : IntermediateField K E)
    [Algebra B C] [IsScalarTower B C E]
    (t : E) (ht : Transcendental C t)
    (h : Algebra.IsGeometricallyIrreducible B C)
    (B' : IntermediateField F E) (C' : IntermediateField K E)
    [Algebra B' C'] [IsScalarTower B' C' E]
    (hB : (IntermediateField.adjoin B {t}).restrictScalars F = B')
    (hC : (IntermediateField.adjoin C {t}).restrictScalars K = C') :
    Algebra.IsGeometricallyIrreducible B' C' := by
  let A := IntermediateField.adjoin B {t}
  let D := IntermediateField.adjoin C {t}
  let : Algebra A D := (Subfield.inclusion (adjoin_base_le B C E {t})).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hD : Algebra.IsGeometricallyIrreducible A D :=
    isGeometricallyIrreducible_adjoin_transcendental h ht
  let eB : A ≃+* B' := (IntermediateField.equivOfEq hB).toRingEquiv
  let eC : D ≃+* C' := (IntermediateField.equivOfEq hC).toRingEquiv
  exact isGeometricallyIrreducible_of_equiv_overfield (E := E) eB eC
    (fun _ ↦ rfl) (fun _ ↦ rfl) hD
private theorem isGeometricallyIrreducible_adjoin_finset
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} (x : ι → E) (hx : AlgebraicIndependent K x)
    (hK : Algebra.IsGeometricallyIrreducible F K) (s : Finset ι) :
    ∀ [Algebra (IntermediateField.adjoin F (x '' (s : Set ι)))
        (IntermediateField.adjoin K (x '' (s : Set ι)))]
      [IsScalarTower (IntermediateField.adjoin F (x '' (s : Set ι)))
        (IntermediateField.adjoin K (x '' (s : Set ι))) E],
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F (x '' (s : Set ι)))
      (IntermediateField.adjoin K (x '' (s : Set ι))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro _ _
    have hF : IntermediateField.adjoin F (x '' (↑(∅ : Finset ι) : Set ι)) = ⊥ := by simp
    have hK' : IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι)) = ⊥ := by simp
    let eF := (IntermediateField.botEquiv F E).symm.trans (IntermediateField.equivOfEq hF.symm)
    let eK := (IntermediateField.botEquiv K E).symm.trans (IntermediateField.equivOfEq hK'.symm)
    refine isGeometricallyIrreducible_of_equiv eF.toRingEquiv eK.toRingEquiv
      (RingHom.ext fun a ↦ Subtype.ext ?_) hK
    simp only [RingHom.comp_apply]
    rw [← IntermediateField.algebraMap_apply
        (IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι))),
      ← IsScalarTower.algebraMap_apply
        (IntermediateField.adjoin F (x '' (↑(∅ : Finset ι) : Set ι)))
        (IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι))) E]
    simpa [eF, eK] using IsScalarTower.algebraMap_apply F K E a
  | @insert i s hi ih =>
    intro _ _
    let B := IntermediateField.adjoin F (x '' (s : Set ι))
    let C := IntermediateField.adjoin K (x '' (s : Set ι))
    let B' := IntermediateField.adjoin F (x '' (↑(insert i s) : Set ι))
    let C' := IntermediateField.adjoin K (x '' (↑(insert i s) : Set ι))
    let : Algebra B C := (Subfield.inclusion (adjoin_base_le F K E (x '' (s : Set ι)))).toAlgebra
    have : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hC : Algebra.IsGeometricallyIrreducible B C := ih
    have ht : Transcendental C (x i) :=
      IntermediateField.transcendental_adjoin_iff.mpr (hx.transcendental_adjoin hi)
    apply isGeometricallyIrreducible_adjoin_of_restrictScalars_eq B C (x i) ht hC B' C' <;>
    · rw [IntermediateField.adjoin_adjoin_left]
      congr 1
      simp [Finset.coe_insert, Set.image_insert_eq]
private theorem isGeometricallyIrreducible_of_adjoin_eq_top
    (F K E : Type u) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} [Finite ι] (x : ι → E) (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hK : Algebra.IsGeometricallyIrreducible F K) :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F (Set.range x)) E := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Set E := x '' (↑(Finset.univ : Finset ι) : Set ι)
  let B := IntermediateField.adjoin F s
  let C := IntermediateField.adjoin K s
  let : Algebra B C := (Subfield.inclusion (adjoin_base_le F K E s)).toAlgebra
  have : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hC : Algebra.IsGeometricallyIrreducible B C :=
    isGeometricallyIrreducible_adjoin_finset x hx hK Finset.univ
  have hgen' : C = ⊤ := by simpa only [C, s, Finset.coe_univ, Set.image_univ] using hgen
  let e : C ≃+* E :=
    ((IntermediateField.equivOfEq hgen').trans IntermediateField.topEquiv).toRingEquiv
  have h := isGeometricallyIrreducible_of_equiv (RingEquiv.refl B) e rfl hC
  have hB : B = IntermediateField.adjoin F (Set.range x) := by
    simp only [B, s, Finset.coe_univ, Set.image_univ]
  exact isGeometricallyIrreducible_of_equiv (IntermediateField.equivOfEq hB).toRingEquiv
    (RingEquiv.refl E) rfl h
private theorem algebraicIndependent_adjoin_transcendental
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent F x)
    {t : L} (ht : Transcendental E t) :
    AlgebraicIndependent (IntermediateField.adjoin F {t}) (algebraMap E L ∘ x) := by
  have ht' : AlgebraicIndependent E (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h := (hx.sumElim_comp ht').comp (Equiv.sumComm ι Unit)
    (Equiv.sumComm ι Unit).injective
  have heq : (Sum.elim (fun _ : Unit => t) (algebraMap E L ∘ x)) ∘
      (Equiv.sumComm ι Unit) = Sum.elim (algebraMap E L ∘ x) (fun _ : Unit => t) := by
    funext i
    cases i <;> rfl
  rw [heq] at h
  have h' := (AlgebraicIndependent.sumElim_iff.mp h).2
  rw [Set.range_const] at h'
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h'
private theorem algebraMap_mem_adjoin_image
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (t : L) (s : Set E) {z : E} (hz : z ∈ IntermediateField.adjoin F s) :
    algebraMap E L z ∈
      IntermediateField.adjoin (IntermediateField.adjoin F {t}) (algebraMap E L '' s) := by
  let M := IntermediateField.adjoin (IntermediateField.adjoin F {t}) (algebraMap E L '' s)
  have hle : (IntermediateField.adjoin F s).toSubfield ≤ M.toSubfield.comap (algebraMap E L) := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      show algebraMap E L (algebraMap F E a) ∈ M
      rw [← IsScalarTower.algebraMap_apply F E L]
      exact M.algebraMap_mem (algebraMap F (IntermediateField.adjoin F {t}) a)
    · intro b hb
      exact IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩
  exact hle hz
private theorem adjoin_adjoin_transcendental_eq_top
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {ι : Type*} (x : ι → E)
    (hx : IntermediateField.adjoin F (Set.range x) = ⊤)
    (t : L) (ht : IntermediateField.adjoin E {t} = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap E L ∘ x)) = ⊤ := by
  let A := IntermediateField.adjoin F {t}
  let M := IntermediateField.adjoin A (Set.range (algebraMap E L ∘ x))
  have hE : ∀ z : E, algebraMap E L z ∈ M := by
    intro z
    have hz : z ∈ IntermediateField.adjoin F (Set.range x) := by rw [hx]; trivial
    simpa [M, A, Set.range_comp] using algebraMap_mem_adjoin_image t (Set.range x) hz
  have hle : (IntermediateField.adjoin E {t}).toSubfield ≤ M.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro z ⟨a, rfl⟩
      exact hE a
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact self_mem_adjoin_adjoin t _
  exact top_unique fun z _ ↦ hle (by rw [ht]; trivial)
private theorem ratFunc_ringHom_ext {F L : Type*} [Field F] [CommRing L]
    {f g : RatFunc F →+* L} (hC : ∀ a, f (RatFunc.C a) = g (RatFunc.C a))
    (hX : f RatFunc.X = g RatFunc.X) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
    (Polynomial.ringHom_ext (by simpa using hC) (by simpa using hX))
private theorem ratFunc_algebraMap_C
    {F E : Type u} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap (RatFunc F) (RatFunc E) (RatFunc.C a) = RatFunc.C (algebraMap F E a) := by
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply
    (Polynomial F) (RatFunc F) (RatFunc E),
    IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (RatFunc E)]
  simp [RingHom.algebraMap_toAlgebra]
private theorem ratFunc_algebraMap_X
    {F E : Type u} [Field F] [Field E] [Algebra F E] :
    algebraMap (RatFunc F) (RatFunc E) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply
    (Polynomial F) (RatFunc F) (RatFunc E),
    IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (RatFunc E)]
  simp [RingHom.algebraMap_toAlgebra]
private theorem isGeometricallyIrreducible_of_adjoin_transcendental
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {t : L} (ht : Transcendental E t)
    (hgen : IntermediateField.adjoin E {t} = ⊤)
    (h : Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F {t}) L) :
    Algebra.IsGeometricallyIrreducible F E := by
  let A := IntermediateField.adjoin F {t}
  let f : RatFunc F ≃+* A := (RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)).toRingEquiv
  let g : RatFunc E ≃ₐ[E] L := (RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have hc : (algebraMap A L).comp f =
      g.toRingHom.comp (algebraMap (RatFunc F) (RatFunc E)) := by
    apply ratFunc_ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ratFunc_algebraMap_C]
      show ((RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)) (RatFunc.C a) : L) =
        g (RatFunc.C (algebraMap F E a))
      rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
        ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      exact IsScalarTower.algebraMap_apply F E L a
    · simp only [RingHom.comp_apply, ratFunc_algebraMap_X]
      show ((RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)) RatFunc.X : L) =
        ((RatFunc.algEquivOfTranscendental t ht) RatFunc.X : L)
      simp only [RatFunc.algEquivOfTranscendental_X]
  exact (AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc F E).mpr
    (isGeometricallyIrreducible_of_equiv f.symm g.symm.toRingEquiv
      (comp_symm_eq_of_comp_eq f g.toRingEquiv hc) h)
private theorem adjoin_baseChange_comm
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (s : Set E) (t : L) :
    (IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (algebraMap E L '' s)).toSubfield =
      (IntermediateField.adjoin (IntermediateField.adjoin F s) {t}).toSubfield := by
  let A := IntermediateField.adjoin F {t}
  let B := IntermediateField.adjoin F s
  let D := IntermediateField.adjoin A (algebraMap E L '' s)
  let C := IntermediateField.adjoin B {t}
  have htC : t ∈ C := IntermediateField.mem_adjoin_simple_self B t
  have hAD : t ∈ D := self_mem_adjoin_adjoin t _
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      exact adjoin_base_le F B L {t} a.property
    · rintro _ ⟨b, hb, rfl⟩
      exact C.algebraMap_mem ⟨b, IntermediateField.subset_adjoin F s hb⟩
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨b, rfl⟩
      exact algebraMap_mem_adjoin_image t s b.property
    · intro z hz
      rwa [Set.mem_singleton_iff.mp hz]
theorem isGeometricallyIrreducible_adjoin_linearCombination
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (_hn : 0 < n) (x : Fin n → Ω) (g : Fin n → K)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x)
    (hK : Algebra.IsGeometricallyIrreducible k K)
    (hfg : (⊤ : IntermediateField k K).FG)
    (c : Fin n → k)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec
        (∑ i, algebraMap K Ω (g i) * x i)
        (∑ i, algebraMap K Ω ((algebraMap k K (c i)) * g i))))) :
    let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
    let F : IntermediateField k Ω :=
      IntermediateField.adjoin k (Set.range x ∪ {ξ})
    letI : Algebra F Ω := F.toSubalgebra.toAlgebra
    Algebra.IsGeometricallyIrreducible F Ω := by
  classical
  let L := RatFunc Ω
  let T : L := RatFunc.X
  let k' := IntermediateField.adjoin k {T}
  let K' := IntermediateField.adjoin K {T}
  let : Algebra k' K' := (Subfield.inclusion (adjoin_base_le k K L {T})).toAlgebra
  have : IsScalarTower k' K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x' : Fin n → L := algebraMap Ω L ∘ x
  let g' : Fin n → K' := algebraMap K K' ∘ g
  let c' : Fin n → k' := algebraMap k k' ∘ c
  have hT : Transcendental Ω T := RatFunc.transcendental_X
  have hx' : AlgebraicIndependent K' x' := algebraicIndependent_adjoin_transcendental hx hT
  have hgen' : IntermediateField.adjoin K' (Set.range x') = ⊤ :=
    adjoin_adjoin_transcendental_eq_top x hgen T RatFunc.adjoin_X
  have hK' : Algebra.IsGeometricallyIrreducible k' K' :=
    isGeometricallyIrreducible_adjoin_transcendental hK (hT.of_tower_top K)
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType K K' := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton T))
  have : Algebra.EssFiniteType k K' := Algebra.EssFiniteType.comp k K K'
  have : Algebra.EssFiniteType k' K' := Algebra.EssFiniteType.of_comp k k' K'
  have hfg' : (⊤ : IntermediateField k' K').FG := IntermediateField.fg_top k' K'
  have : Infinite (RatFunc k) := Infinite.of_injective
    (algebraMap (Polynomial k) (RatFunc k)) (IsFractionRing.injective (Polynomial k) (RatFunc k))
  have : Infinite k' := Infinite.of_injective
    (RatFunc.algEquivOfTranscendental T (hT.of_tower_top k))
    (RatFunc.algEquivOfTranscendental T (hT.of_tower_top k)).injective
  let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
  let δ : Ω := ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i)
  have hξ : (∑ i, algebraMap K' L (g' i) * x' i) = algebraMap Ω L ξ := by
    dsimp only [g', x', ξ, Function.comp_apply]
    simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply K K' L,
      IsScalarTower.algebraMap_apply K Ω L]
  have hδ : (∑ i, algebraMap K' L (algebraMap k' K' (c' i) * g' i)) =
      algebraMap Ω L δ := by
    dsimp only [g', c', δ, Function.comp_apply]
    simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply k k' K',
      ← IsScalarTower.algebraMap_apply k K' L, ← IsScalarTower.algebraMap_apply K K' L,
      ← IsScalarTower.algebraMap_apply K Ω L, ← IsScalarTower.algebraMap_apply k K L]
  have hind' : AlgebraicIndependent k'
      (Sum.elim x' (Bool.rec (∑ i, algebraMap K' L (g' i) * x' i)
        (∑ i, algebraMap K' L (algebraMap k' K' (c' i) * g' i)))) := by
    have h := algebraicIndependent_adjoin_transcendental hind hT
    rw [hξ, hδ]
    convert h using 1
    · funext i
      cases i with
      | inl i => rfl
      | inr b => cases b <;> rfl
    · rfl
  have hL := isGeometricallyIrreducible_linearCombination_of_infinite k' K' L n x' g'
    hgen' hx' (isGeometricallyIrreducible_of_adjoin_eq_top k' K' L x' hx' hgen' hK')
    hfg' c' hind'
  rw [hξ] at hL
  have hs : Set.range x' ∪ {algebraMap Ω L ξ} =
      algebraMap Ω L '' (Set.range x ∪ {ξ}) := by
    simp only [Set.image_union, Set.image_singleton, ← Set.range_comp, x']
  rw [hs] at hL
  let F := IntermediateField.adjoin k (Set.range x ∪ {ξ})
  let D := IntermediateField.adjoin k' (algebraMap Ω L '' (Set.range x ∪ {ξ}))
  let C := IntermediateField.adjoin F {T}
  let e : D ≃+* C := subfieldRingEquivOfMemIff D C (RingEquiv.refl L) fun z ↦
    Iff.of_eq (congrArg (fun S : Subfield L ↦ z ∈ S)
      (adjoin_baseChange_comm (Set.range x ∪ {ξ}) T))
  have hC : Algebra.IsGeometricallyIrreducible C L :=
    isGeometricallyIrreducible_of_equiv e (RingEquiv.refl L) rfl hL
  exact isGeometricallyIrreducible_of_adjoin_transcendental hT RatFunc.adjoin_X hC
end Algebra
end
end PortModule10
section ChartFunctionFieldHelpers
namespace Algebra
universe u
open MvPolynomial
section FunctionField
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] {σ : Type*}
  [Algebra (MvPolynomial σ K) Ω] [IsScalarTower K (MvPolynomial σ K) Ω]
  [IsFractionRing (MvPolynomial σ K) Ω]
theorem algebraicIndependent_algebraMap_X :
    AlgebraicIndependent K
      (fun i : σ => algebraMap (MvPolynomial σ K) Ω (X i)) :=
  (MvPolynomial.algebraicIndependent_X σ K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω)
    (IsFractionRing.injective (MvPolynomial σ K) Ω)
theorem adjoin_range_algebraMap_X_eq_top :
    IntermediateField.adjoin K
      (Set.range fun i : σ => algebraMap (MvPolynomial σ K) Ω (X i)) = ⊤ := by
  have himage : (Set.range fun i : σ ↦ algebraMap (MvPolynomial σ K) Ω (X i)) =
      IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω ''
        Set.range (X : σ → MvPolynomial σ K) := by
    rw [← Set.range_comp]; rfl
  have hrange : (IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω).range =
      Algebra.adjoin K
        (Set.range fun i : σ ↦ algebraMap (MvPolynomial σ K) Ω (X i)) := by
    rw [himage, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
  have h := IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq
    (g := IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω) (f := AlgHom.id K Ω)
    (by ext <;> rfl) hrange
  rw [AlgHom.fieldRange_eq_top.mpr fun y ↦ ⟨y, rfl⟩] at h
  exact h.symm
end FunctionField
end Algebra
end ChartFunctionFieldHelpers
section PortModule11
section
universe u
open MvPolynomial
namespace Algebra
theorem transcendental_algebraMap_mul_add {S A : Type*} [CommRing S] [IsDomain S] [CommRing A]
    [IsDomain A] [Algebra S A] {t : A} (ht : Transcendental S t) {a : S}
    (ha : algebraMap S A a ≠ 0) (b : S) :
    Transcendental S (algebraMap S A a * t + algebraMap S A b) := by
  intro h
  have h1 : IsAlgebraic S (algebraMap S A a * t) := by
    simpa using h.sub (isAlgebraic_algebraMap (R := S) (A := A) b)
  exact ht (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero ha)
    (isAlgebraic_algebraMap a) h1)
section LineCut
variable {E L Ω : Type u} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra L Ω]
  [Algebra E Ω] [IsScalarTower E L Ω]
theorem algebraicIndependent_lineCut {ι : Type*} {x : Fin 2 → Ω} (hx : AlgebraicIndependent L x)
    {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    AlgebraicIndependent E fun o : Option (Fin 2 ⊕ Option ι) =>
      o.elim (algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1)
        (Sum.elim x fun o' => algebraMap L Ω (o'.elim s w)) := by
  set Z : Fin 2 ⊕ Option ι → Ω := Sum.elim x fun o' => algebraMap L Ω (o'.elim s w) with hZ
  have h1 := h.sumElim_comp hx
  let f : Option (Fin 2 ⊕ Option ι) → Fin 2 ⊕ Option (Option ι) := fun o =>
    o.elim (Sum.inr (some none))
      (Sum.elim Sum.inl fun o' => Sum.inr (o'.elim none fun j => some (some j)))
  have hf : Function.Injective f := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [f]
  have h2 := h1.comp f hf
  have hfam : (Sum.elim x (algebraMap L Ω ∘ fun o : Option (Option ι) =>
      o.elim s fun o' => o'.elim t w)) ∘ f = fun o => o.elim (algebraMap L Ω t) Z := by
    funext o
    rcases o with _ | _ | _ | _ <;> simp [f, Z]
  rw [hfam, AlgebraicIndependent.option_iff] at h2
  refine AlgebraicIndependent.option_iff.mpr ⟨h2.1, ?_⟩
  let S := Algebra.adjoin E (Set.range Z)
  let a : S := ⟨x 0, Algebra.subset_adjoin ⟨Sum.inl 0, rfl⟩⟩
  let b : S := -(⟨algebraMap L Ω s, Algebra.subset_adjoin ⟨Sum.inr none, rfl⟩⟩ *
    ⟨x 1, Algebra.subset_adjoin ⟨Sum.inl 1, rfl⟩⟩)
  have hrw : algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1 =
      algebraMap S Ω a * algebraMap L Ω t + algebraMap S Ω b := by
    simp only [a, b, map_neg, map_mul]
    show _ = x 0 * _ + -(algebraMap L Ω s * x 1)
    ring
  rw [hrw]
  exact transcendental_algebraMap_mul_add h2.2 (hx.ne_zero 0) b
theorem isGeometricallyIrreducible_lineCut [hL : Algebra.IsGeometricallyIrreducible E L]
    (hfg : (⊤ : IntermediateField E L).FG) {ι : Type*} {x : Fin 2 → Ω}
    (hgen : IntermediateField.adjoin L (Set.range x) = ⊤) (hx : AlgebraicIndependent L x)
    {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    letI F := IntermediateField.adjoin E
      (Set.range x ∪ {algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1})
    letI : Algebra F Ω := F.toSubalgebra.toAlgebra
    Algebra.IsGeometricallyIrreducible F Ω := by
  have hAI := algebraicIndependent_lineCut hx h
  have hξ : ∑ i, algebraMap L Ω (![t, -s] i) * x i =
      algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1 := by
    simp [Fin.sum_univ_two]
    ring
  let f : Fin 2 ⊕ Bool → Option (Fin 2 ⊕ Option ι) :=
    Sum.elim (fun i => some (Sum.inl i)) fun b => b.rec none (some (Sum.inr none))
  have hf : Function.Injective f := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [f]
  have key := isGeometricallyIrreducible_adjoin_linearCombination E L Ω 2 (by norm_num) x
    ![t, -s] hgen hx hL hfg ![0, -1] (by
      convert hAI.comp f hf using 1
      funext o
      rcases o with i | _ | _
      · simp [f]
      · simp [f, hξ]
      · simp [f])
  exact hξ ▸ key
theorem algebraicIndependent_adjoin_lineCut {ι : Type*} {x : Fin 2 → Ω}
    (hx : AlgebraicIndependent L x) {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    AlgebraicIndependent
      (IntermediateField.adjoin E
        (Set.range x ∪ {algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1}))
      fun o : Option ι => algebraMap L Ω (o.elim s w) := by
  have hAI := algebraicIndependent_lineCut hx h
  set ξ := algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1
  let X : Option (Fin 2) → Ω := fun o => o.elim ξ x
  let f : Option ι ⊕ Option (Fin 2) → Option (Fin 2 ⊕ Option ι) :=
    Sum.elim (fun o => some (Sum.inr o)) fun o => o.elim none fun i => some (Sum.inl i)
  have hf : Function.Injective f := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [f]
  have h2 := hAI.comp f hf
  have hfam : (fun o : Option (Fin 2 ⊕ Option ι) =>
      o.elim ξ (Sum.elim x fun o' => algebraMap L Ω (o'.elim s w))) ∘ f =
      Sum.elim (fun o : Option ι => algebraMap L Ω (o.elim s w)) X := by
    funext o
    rcases o with (_ | _) | (_ | _) <;> simp [f, X]
  rw [hfam, AlgebraicIndependent.sumElim_iff] at h2
  have hrange : Set.range X = Set.range x ∪ {ξ} := by
    rw [Set.union_singleton]
    exact Option.range_elim ξ x
  rw [← hrange, IntermediateField.algebraicIndependent_adjoin_iff]
  exact h2.2
end LineCut
section Adjoin
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] [Algebra k K] [Algebra k E]
  [Algebra E L] [Algebra k L] [Algebra K L] [IsScalarTower k E L] [IsScalarTower k K L]
theorem adjoin_eq_top_of_image_subset {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {T : Set L}
    (hST : algebraMap K L '' S ⊆ IntermediateField.adjoin E T) :
    IntermediateField.adjoin E T = ⊤ := by
  refine top_le_iff.mp (h.symm.trans_le ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin k S := hS ▸ IntermediateField.mem_top
  have hmap : IsScalarTower.toAlgHom k K L z ∈
      (IntermediateField.adjoin k S).map (IsScalarTower.toAlgHom k K L) := ⟨z, hz, rfl⟩
  rw [IntermediateField.adjoin_map] at hmap
  have hle : IntermediateField.adjoin k (IsScalarTower.toAlgHom k K L '' S) ≤
      (IntermediateField.adjoin E T).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    exact hST
  exact hle hmap
theorem fg_top_of_adjoin_range_eq_top (hfg : (⊤ : IntermediateField k K).FG)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) :
    (⊤ : IntermediateField E L).FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image (algebraMap K L), (adjoin_eq_top_of_image_subset hS h ?_)⟩
  intro z hz
  exact IntermediateField.subset_adjoin E _ (by simpa using hz)
omit [Algebra k K] [Algebra k E] [Algebra k L] [IsScalarTower k E L] [IsScalarTower k K L] in
theorem adjoin_range_algebraMap_eq_top_of_subset {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra E Ω]
    [IsScalarTower E L Ω] [Algebra K Ω] [IsScalarTower K L Ω] {ι : Type*} {x : ι → Ω}
    (hgen : IntermediateField.adjoin L (Set.range x) = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤)
    (F : IntermediateField E Ω) (hx : Set.range x ⊆ F) :
    IntermediateField.adjoin F (Set.range (algebraMap K Ω)) = ⊤ := by
  set M := IntermediateField.adjoin F (Set.range (algebraMap K Ω))
  have hL : ∀ l : L, algebraMap L Ω l ∈ M := by
    intro l
    have hl : l ∈ IntermediateField.adjoin E (Set.range (algebraMap K L)) :=
      h ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom E L Ω l ∈
        (IntermediateField.adjoin E (Set.range (algebraMap K L))).map
          (IsScalarTower.toAlgHom E L Ω) := ⟨l, hl, rfl⟩
    rw [IntermediateField.adjoin_map] at hmap
    have hle : IntermediateField.adjoin E
        (IsScalarTower.toAlgHom E L Ω '' Set.range (algebraMap K L)) ≤ M.restrictScalars E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨z, IsScalarTower.algebraMap_apply K L Ω z⟩
    exact hle hmap
  refine top_le_iff.mp fun z _ => ?_
  have hz : z ∈ IntermediateField.adjoin L (Set.range x) := hgen ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin L (Set.range x)).toSubfield ≤ M.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
    · exact hL l
    · exact M.algebraMap_mem (⟨x i, hx ⟨i, rfl⟩⟩ : F)
  exact hle hz
omit [Algebra k K] [Algebra K L] [IsScalarTower k K L] [Algebra E L] [Algebra k L]
  [IsScalarTower k E L] in
theorem adjoin_range_comp_union_eq_restrictScalars {Ω : Type*} [Field Ω] [Algebra E Ω]
    [Algebra k Ω] [IsScalarTower k E Ω] {ι : Type*} {p : ι → E}
    (hp : IntermediateField.adjoin k (Set.range p) = ⊤) (T : Set Ω) :
    IntermediateField.adjoin k (Set.range (algebraMap E Ω ∘ p) ∪ T) =
      (IntermediateField.adjoin E T).restrictScalars k := by
  set M := IntermediateField.adjoin k (Set.range (algebraMap E Ω ∘ p) ∪ T)
  refine le_antisymm ?_ fun z hz => ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hT)
    · exact IntermediateField.algebraMap_mem _ (p i)
    · exact IntermediateField.subset_adjoin E T hT
  · have hE : ∀ e : E, algebraMap E Ω e ∈ M := by
      intro e
      have he : e ∈ IntermediateField.adjoin k (Set.range p) := hp ▸ IntermediateField.mem_top
      have hmap : IsScalarTower.toAlgHom k E Ω e ∈
          (IntermediateField.adjoin k (Set.range p)).map (IsScalarTower.toAlgHom k E Ω) :=
        ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
      exact IntermediateField.adjoin.mono k _ _ Set.subset_union_left hmap
    have hz' : z ∈ IntermediateField.adjoin E T := hz
    have hle : (IntermediateField.adjoin E T).toSubfield ≤ M.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨e, rfl⟩ | hT)
      · exact hE e
      · exact IntermediateField.subset_adjoin k _ (Set.mem_union_right _ hT)
    exact hle hz'
omit [Algebra k K] [Algebra K L] [IsScalarTower k K L] [Algebra E L] [Algebra k L]
  [IsScalarTower k E L] in
theorem adjoin_range_eq_top_of_restrictScalars {Ω : Type*} [Field Ω] [Algebra E Ω] [Algebra k Ω]
    [IsScalarTower k E Ω] (F : IntermediateField E Ω) [IsScalarTower k F Ω] {ι : Type*}
    (q : ι → F)
    (hq : IntermediateField.adjoin k (Set.range (algebraMap F Ω ∘ q)) = F.restrictScalars k) :
    IntermediateField.adjoin k (Set.range q) = ⊤ := by
  apply IntermediateField.map_injective (IsScalarTower.toAlgHom k F Ω)
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rw [show (⇑(IsScalarTower.toAlgHom k F Ω) ∘ q) = algebraMap F Ω ∘ q from rfl, hq]
  ext z
  simp only [IntermediateField.mem_restrictScalars, IntermediateField.mem_map,
    IntermediateField.mem_top, true_and, IsScalarTower.coe_toAlgHom']
  exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
end Adjoin
section Reindex
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
theorem algebraicIndependent_lastCases {β : Type*} {n : ℕ} {a : β → A} {b : Fin n × β → A}
    (h : AlgebraicIndependent R (Sum.elim a b)) :
    AlgebraicIndependent R fun q : Fin (n + 1) × β =>
      Fin.lastCases (motive := fun _ => β → A) a (fun i j => b (i, j)) q.1 q.2 := by
  let φ : Fin (n + 1) × β → β ⊕ (Fin n × β) := fun q =>
    Fin.lastCases (motive := fun _ => β ⊕ (Fin n × β)) (Sum.inl q.2) (fun i => Sum.inr (i, q.2))
      q.1
  have hφ : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [φ]
  convert h.comp φ hφ using 1
  funext ⟨i, j⟩
  induction i using Fin.lastCases <;> simp [φ]
theorem range_lastCases {α β : Type*} {n : ℕ} (a : β → α) (b : Fin n × β → α) :
    (Set.range fun q : Fin (n + 1) × β =>
      Fin.lastCases (motive := fun _ => β → α) a (fun i j => b (i, j)) q.1 q.2) =
      Set.range b ∪ Set.range a := by
  ext z
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨j, by simp⟩
    | cast i => exact Or.inl ⟨(i, j), by simp⟩
  · rintro (⟨⟨i, j⟩, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨(i.castSucc, j), by simp⟩
    · exact ⟨(Fin.last n, j), by simp⟩
theorem algebraicIndependent_three_of_option {ι : Type*} {ξ : A} {x : Fin 2 → A} {z : ι → A}
    (h : AlgebraicIndependent R fun o : Option (Fin 2 ⊕ ι) => o.elim ξ (Sum.elim x z)) :
    AlgebraicIndependent R ![x 0, x 1, ξ] := by
  let f : Fin 3 → Option (Fin 2 ⊕ ι) := ![some (Sum.inl 0), some (Sum.inl 1), none]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  convert h.comp f hf using 1
  funext j
  fin_cases j <;> rfl
theorem range_three {α : Type*} (x : Fin 2 → α) (ξ : α) :
    Set.range ![x 0, x 1, ξ] = Set.range x ∪ {ξ} := by
  ext z
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Fin.exists_fin_succ]
  simp [eq_comm, or_assoc]
end Reindex
section GenericLine
end GenericLine
end Algebra
end
end PortModule11
section PortModule12
section
open Polynomial IntermediateField
namespace IntermediateField
theorem adjoin_simple_smul {K L : Type*} [Field K] [Field L] [Algebra K L] {c : K}
    (hc : c ≠ 0) (x : L) : K⟮c • x⟯ = K⟮x⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [adjoin_simple_le_iff]
  · rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem _ c) (mem_adjoin_simple_self K x)
  · have hmem : algebraMap K L c⁻¹ * (c • x) ∈ K⟮c • x⟯ :=
      mul_mem (algebraMap_mem _ c⁻¹) (mem_adjoin_simple_self K (c • x))
    rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
end IntermediateField
namespace Polynomial
theorem minpoly_scaleRoots_smul {K L : Type*} [Field K] [Field L] [Algebra K L] {c : K}
    (hc : c ≠ 0) {x : L} (hx : IsIntegral K x) :
    (minpoly K x).scaleRoots c = minpoly K (c • x) := by
  have key : ∀ (d : K) (y : L) (q : K[X]), aeval y q = 0 →
      aeval (d • y) (q.scaleRoots d) = 0 := fun d y q hq => by
    simpa only [aeval_def, ← Algebra.smul_def] using
      scaleRoots_eval₂_eq_zero (p := q) (algebraMap K L) (r := y) (s := d) hq
  refine minpoly.unique K (c • x) ((monic_scaleRoots_iff c).mpr (minpoly.monic hx))
    (key c x _ (minpoly.aeval K x)) ?_
  intro q hqmonic hq
  calc ((minpoly K x).scaleRoots c).degree
      = (minpoly K x).degree := degree_scaleRoots _
    _ ≤ (q.scaleRoots c⁻¹).degree :=
        minpoly.min K x ((monic_scaleRoots_iff c⁻¹).mpr hqmonic) <| by
          simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using key c⁻¹ (c • x) q hq
    _ = q.degree := degree_scaleRoots _
end Polynomial
namespace Field
variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
theorem exists_integral_primitive_element_of_isFractionRing :
    ∃ (F : R[X]) (β : L), F.Monic ∧ F.map (algebraMap R K) = minpoly K β ∧ K⟮β⟯ = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K α := IsIntegral.of_finite K α
  set P : K[X] := minpoly K α with hPdef
  have hPmonic : P.Monic := minpoly.monic hint
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    (Finset.range (P.natDegree + 1)) P.coeff
  set c : K := algebraMap R K (b : R) with hcdef
  have hc0 : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hlifts : P.scaleRoots c ∈ lifts (algebraMap R K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n P.natDegree with hn | hn | hn
    · obtain ⟨r, hr⟩ := hb n (Finset.mem_range.mpr (by lia))
      refine ⟨r * (b : R) ^ (P.natDegree - n - 1), ?_⟩
      have hpow : c ^ (P.natDegree - n) = c * c ^ (P.natDegree - n - 1) := by
        rw [← pow_succ']
        congr 1
        lia
      rw [Algebra.smul_def, ← hcdef] at hr
      rw [map_mul, map_pow, hpow, ← hcdef, ← mul_assoc, hr]
      ring
    · subst hn
      rw [hPmonic.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact ⟨1, map_one _⟩
    · rw [P.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨F, hFmap, -, hFmonic⟩ :=
    lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff c).mpr hPmonic)
  refine ⟨F, c • α, hFmonic, ?_, ?_⟩
  · rw [hFmap, hPdef, minpoly_scaleRoots_smul hc0 hint]
  · rw [IntermediateField.adjoin_simple_smul hc0, hα]
end Field
end
end PortModule12
section PortModule13
section
universe u
open Polynomial
namespace Field
theorem exists_primitive_hypersurface_model (k K : Type u) [Field k] [PerfectField k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : IsEmpty ((∅ : Finset K) : Set K) := by simp
    exact hz ((hs.isEmpty_iff_isAlgebraic.mp inferInstance).isAlgebraic z)
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hne.card_pos; lia⟩
  let e : (s : Set K) ≃ Fin (n + 1) := s.equivFin.trans (finCongr hn)
  let t : Fin (n + 1) → K := fun i => (e.symm i : K)
  have ht : AlgebraicIndependent k t := hs.1.comp e.symm e.symm.injective
  have hrange : Set.range t = (s : Set K) :=
    (e.symm.surjective.range_comp _).trans Subtype.range_coe
  set M := IntermediateField.adjoin k (Set.range t) with hM
  have : Algebra.IsSeparable M K := by rwa [hM, hrange]
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp k M K
  have : FiniteDimensional M K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let R0 := MvPolynomial (Fin (n + 1)) k
  let tM : Fin (n + 1) → M := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  let : Algebra R0 M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R0, (algebraMap R0 M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R0 M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  have : FaithfulSMul R0 M := (faithfulSMul_iff_algebraMap_injective R0 M).mpr hinj
  have : IsFractionRing R0 M := by
    refine IsFractionRing.of_field R0 M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  obtain ⟨F, β, hFm, hFmin, hβ⟩ :=
    Field.exists_integral_primitive_element_of_isFractionRing (R := R0) (K := M) (L := K)
  let : Algebra R0 K := ((algebraMap M K).comp (algebraMap R0 M)).toAlgebra
  have : IsScalarTower R0 M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R0 K :=
    RingHom.ext fun f => (hval f).symm
  have : Module.IsTorsionFree R0 K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hint : IsIntegral R0 β := ⟨F, hFm, by
    rw [← aeval_def, ← aeval_map_algebraMap M, hFmin, minpoly.aeval]⟩
  have hmin : minpoly R0 β = F := by
    apply map_injective (algebraMap R0 M) hinj
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' M hint, hFmin]
  refine ⟨n, t, β, F, ht, hFm, fun f => ?_, ?_, ?_⟩
  · rw [hAeq, ← aeval_def, ← hmin]
    exact minpoly.isIntegrallyClosed_dvd_iff hint f
  · rw [hAeq, ← aeval_def, ← aeval_map_algebraMap M, ← derivative_map, hFmin]
    exact (Algebra.IsSeparable.isSeparable M β).aeval_derivative_ne_zero (minpoly.aeval M β)
  · rw [← IntermediateField.adjoin_adjoin_left, ← hM, hβ, IntermediateField.restrictScalars_top]
end Field
end
end PortModule13
namespace Algebra
universe u
open MvPolynomial
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
theorem exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsGeometricallyIrreducible k K]
    (hfg : (⊤ : IntermediateField k K).FG) (n : ℕ) {ι : Type u} (s : K) (t : Fin n → K)
    (w : ι → K)
    (hind : AlgebraicIndependent k fun o : Option (Fin n ⊕ ι) => o.elim s (Sum.elim t w)) :
    ∃ (E L : Type u) (_ : Field E) (_ : Field L) (_ : Algebra k E) (_ : Algebra E L)
      (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k E L) (_ : IsScalarTower k K L)
      (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Algebra.IsGeometricallyIrreducible E L ∧
      IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤ ∧
      AlgebraicIndependent E (fun o : Option ι => algebraMap K L (o.elim s w)) ∧
      AlgebraicIndependent K
        (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) ∧
      IntermediateField.adjoin K
        (Set.range fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) = ⊤ ∧
      ∀ i, algebraMap K L (t i) * algebraMap E L (p i 0) =
        algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L s := by
  induction n generalizing ι with
  | zero =>
    refine ⟨k, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, Fin.elim0, ?_, ?_, inferInstance, ?_, ?_, ?_, ?_,
      fun i => i.elim0⟩
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
    · simp
    · let f : Option ι → Option (Fin 0 ⊕ ι) := fun o => o.elim none fun j => some (Sum.inr j)
      have hf : Function.Injective f := by
        rintro (_ | _) (_ | _) <;> simp [f]
      convert hind.comp f hf using 1
      funext o
      rcases o with _ | _ <;> simp [f]
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
  | succ n ih =>
    let w' : Option ι → K := fun o => o.elim (t (Fin.last n)) w
    let g : Option (Fin n ⊕ Option ι) → Option (Fin (n + 1) ⊕ ι) := fun o =>
      o.elim none (Sum.elim (fun i => some (Sum.inl i.castSucc))
        fun o' => o'.elim (some (Sum.inl (Fin.last n))) fun j => some (Sum.inr j))
    have hg : Function.Injective g := by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [g, Fin.castSucc_ne_last, Fin.castSucc_inj,
        (Fin.castSucc_ne_last _).symm]
    have hind' : AlgebraicIndependent k fun o : Option (Fin n ⊕ Option ι) =>
        o.elim s (Sum.elim (t ∘ Fin.castSucc) w') := by
      convert hind.comp g hg using 1
      funext o
      rcases o with _ | _ | _ | _ <;> simp [g, w']
    obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hL, hLgen, hsw, hparind, hpargen, hrel⟩ :=
      ih (t ∘ Fin.castSucc) w' hind'
    clear ih hind hind' hg
    let Ω := FractionRing (MvPolynomial (Fin 2) L)
    let x : Fin 2 → Ω := fun i => algebraMap (MvPolynomial (Fin 2) L) Ω (X i)
    have hxgen : IntermediateField.adjoin L (Set.range x) = ⊤ :=
      adjoin_range_algebraMap_X_eq_top L Ω
    have hx : AlgebraicIndependent L x := algebraicIndependent_algebraMap_X L Ω
    have hLfg : (⊤ : IntermediateField E L).FG := fg_top_of_adjoin_range_eq_top hfg hLgen
    have hcut : AlgebraicIndependent E fun o : Option (Option ι) =>
        o.elim (algebraMap K L s) fun o' => o'.elim (algebraMap K L (t (Fin.last n)))
          (algebraMap K L ∘ w) := by
      convert hsw using 1
      funext o
      rcases o with _ | _ | _ <;> simp [w']
    set ξ : Ω := algebraMap L Ω (algebraMap K L (t (Fin.last n))) * x 0 -
      algebraMap L Ω (algebraMap K L s) * x 1 with hξ
    let F := IntermediateField.adjoin E (Set.range x ∪ {ξ})
    have hFgi : Algebra.IsGeometricallyIrreducible F Ω :=
      isGeometricallyIrreducible_lineCut hLfg hxgen hx hcut
    have hFind := algebraicIndependent_adjoin_lineCut (Ω := Ω) hx hcut
    have hAI := algebraicIndependent_lineCut (Ω := Ω) hx hcut
    have hxF : ∀ i, x i ∈ F := fun i =>
      IntermediateField.subset_adjoin E _ (Set.mem_union_left _ ⟨i, rfl⟩)
    have hξF : ξ ∈ F := IntermediateField.subset_adjoin E _ (Set.mem_union_right _ rfl)
    have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
    let newp : Fin 3 → F := ![⟨x 0, hxF 0⟩, ⟨x 1, hxF 1⟩, ⟨ξ, hξF⟩]
    let p' : Fin (n + 1) → Fin 3 → F :=
      Fin.lastCases newp fun i j => algebraMap E F (p i j)
    have hcomp : algebraMap F Ω ∘ newp = ![x 0, x 1, ξ] := by
      funext j
      fin_cases j <;> rfl
    have hparfun :
        (fun q : Fin (n + 1) × Fin 2 => algebraMap F Ω (p' q.1 q.2.castSucc)) =
        (fun q : Fin (n + 1) × Fin 2 =>
          Fin.lastCases (motive := fun _ => Fin 2 → Ω) x
            (fun i j => algebraMap L Ω (algebraMap E L (p i j.castSucc))) q.1 q.2) := by
      funext ⟨i, j⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [p', Fin.lastCases_last]
        fin_cases j <;> rfl
      | cast i =>
        simp only [p', Fin.lastCases_castSucc]
        change algebraMap F Ω (algebraMap E F (p i j.castSucc)) =
          algebraMap L Ω (algebraMap E L (p i j.castSucc))
        rw [← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E L Ω]
    refine ⟨F, Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, this, inferInstance, p', ?_, ?_, hFgi, ?_, ?_, ?_, ?_, ?_⟩
    · have hold : AlgebraicIndependent k fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2) :=
        hpind.map' (f := IsScalarTower.toAlgHom k E F) (algebraMap E F).injective
      have hnew : AlgebraicIndependent E newp := by
        refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom E F Ω) ?_
        rw [show (⇑(IsScalarTower.toAlgHom E F Ω) ∘ newp) = algebraMap F Ω ∘ newp from rfl, hcomp]
        exact algebraicIndependent_three_of_option hAI
      have hrange : Set.range (fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)) ⊆
          Set.range (algebraMap E F) := fun _ ⟨q, hq⟩ => ⟨p q.1 q.2, hq⟩
      have hkEF : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun c =>
        Subtype.ext (IsScalarTower.algebraMap_apply k E Ω c)
      have hsum := hold.sumElim_of_tower (S := E) hrange hnew
      have hfin := algebraicIndependent_lastCases hsum
      exact hfin
    · refine adjoin_range_eq_top_of_restrictScalars F _ ?_
      rw [← adjoin_range_comp_union_eq_restrictScalars hpgen, ← range_three x ξ, Set.range_comp]
      have hr := range_lastCases newp fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)
      rw [show (fun q : Fin (n + 1) × Fin 3 => p' q.1 q.2) = _ from rfl, hr, Set.image_union,
        ← Set.range_comp, ← Set.range_comp, hcomp]
      rfl
    · exact adjoin_range_algebraMap_eq_top_of_subset hxgen hLgen F
        (by rintro _ ⟨i, rfl⟩; exact hxF i)
    · convert hFind using 1
      funext o
      rcases o with _ | _ <;> simp [IsScalarTower.algebraMap_apply K L Ω]
    · rw [hparfun]
      have hsum : AlgebraicIndependent K
          (Sum.elim x (algebraMap L Ω ∘
            (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))) :=
        AlgebraicIndependent.sumElim_comp (R := K) (S := L) (A := Ω)
          (x := fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc))
          (y := x) hparind hx
      exact algebraicIndependent_lastCases (R := K) (A := Ω) (β := Fin 2)
        (n := n) (a := x)
        (b := fun q : Fin n × Fin 2 =>
          algebraMap L Ω (algebraMap E L (p q.1 q.2.castSucc))) hsum
    · rw [hparfun, range_lastCases (α := Ω) (β := Fin 2) (n := n) x
        (fun q : Fin n × Fin 2 => algebraMap L Ω (algebraMap E L (p q.1 q.2.castSucc)))]
      change IntermediateField.adjoin K
        (Set.range (algebraMap L Ω ∘
          (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc))) ∪
          Set.range x) = ⊤
      rw [adjoin_range_comp_union_eq_restrictScalars (k := K) (E := L) (Ω := Ω)
        hpargen (Set.range x), hxgen, IntermediateField.restrictScalars_top]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [p', newp, Fin.lastCases_last]
        show _ * x 0 = ξ + x 1 * _
        rw [hξ, IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s]
        ring
      | cast i =>
        have h := congrArg (algebraMap L Ω) (hrel i)
        simp only [p', Fin.lastCases_castSucc, map_mul, map_add, Function.comp_apply] at h ⊢
        rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s,
          ← IsScalarTower.algebraMap_apply E F Ω, ← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E F Ω, IsScalarTower.algebraMap_apply E L Ω,
          IsScalarTower.algebraMap_apply E L Ω (p i 2),
          IsScalarTower.algebraMap_apply E L Ω (p i 1)]
        exact h
end Algebra
section MinimalPrimeHelpers
variable (R : Type*) [CommSemiring R]
noncomputable def localizationProdMap :
    R →+* (∀ p : minimalPrimes R, @Localization.AtPrime R _ p.1 p.2.isPrime) :=
  RingHom.pi (fun p =>
    haveI : p.val.IsPrime := p.property.isPrime
    algebraMap R (Localization.AtPrime (p.val : Ideal R)))
@[simp]
theorem localizationProdMap_apply (x : R) (p : minimalPrimes R) :
    haveI := p.2.isPrime
    localizationProdMap R x p = algebraMap R (Localization.AtPrime p.1) x :=
  rfl
variable {R} in
lemma nilradical_eq_sInf_minimalPrimes :
    nilradical R = sInf (minimalPrimes R) := by
  rw [nilradical_eq_sInf]
  refine le_antisymm (le_sInf fun p hp ↦ sInf_le hp.isPrime) (le_sInf fun p hp ↦ ?_)
  have : p.IsPrime := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  exact (sInf_le hq).trans hqp
lemma sInf_minimalPrimes_eq_bot [IsReduced R] :
    sInf (minimalPrimes R) = (⊥ : Ideal R) :=
  (nilradical_eq_sInf_minimalPrimes R).symm.trans (nilradical_eq_zero R)
lemma eq_zero_iff_mem_all_minimalPrimes [IsReduced R] (x : R) :
    x = 0 ↔ ∀ p ∈ minimalPrimes R, x ∈ p := by
  refine ⟨fun hx p _ ↦ hx ▸ p.zero_mem, fun hx ↦ ?_⟩
  have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
  rwa [sInf_minimalPrimes_eq_bot, Ideal.mem_bot] at hmem
lemma krullDimLE_localization_atPrime_minimal
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    Ring.KrullDimLE 0 (Localization.AtPrime p) :=
  have := hp.isPrime
  .of_isLocalization p hp _
lemma isField_localizationAtPrime_of_minimal (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    IsField (Localization.AtPrime p) := by
  have := hp.isPrime
  have := krullDimLE_localization_atPrime_minimal R p hp
  exact Ring.KrullDimLE.isField_of_isReduced
lemma algebraMap_eq_zero_iff_atPrime
    (p : Ideal R) [p.IsPrime] (x : R) :
    (algebraMap R (Localization.AtPrime p)) x = 0 ↔
      ∃ s : p.primeCompl, (s : R) * x = 0 :=
  IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x
lemma mem_prime_of_smul_eq_zero
    (p : Ideal R) [hp : p.IsPrime] (x s : R) (hs : s ∉ p) (h : s * x = 0) :
    x ∈ p :=
  (hp.mem_or_mem (h ▸ p.zero_mem : s * x ∈ p)).resolve_left hs
theorem localizationProdMap_injective (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (localizationProdMap R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (eq_zero_iff_mem_all_minimalPrimes R x).mpr fun p hp ↦ ?_
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp (by simpa using congrFun hx ⟨p, hp⟩)
  exact mem_prime_of_smul_eq_zero R p x s s.property hs
theorem minimal_prime_reduced_localization_isField
    (R : Type*) [CommRing R] [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  exact isField_localizationAtPrime_of_minimal R p hp
end MinimalPrimeHelpers
section SeparableBaseChange
section
open scoped TensorProduct
namespace Stacks.GeometricallyReduced.SeparableBaseChange
theorem _root_.isReduced_congr {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsReduced R ↔ IsReduced S :=
  ⟨fun _ => isReduced_of_injective e.symm e.symm.injective,
    fun _ => isReduced_of_injective e e.injective⟩
private theorem isReduced_tensorProduct_comm {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] : IsReduced (A ⊗[R] B) ↔ IsReduced (B ⊗[R] A) :=
  isReduced_congr (Algebra.TensorProduct.comm R A B).toRingEquiv
theorem isReduced_tensorProduct_of_injective_right {R A S B : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] [CommRing S] [CommRing B] [Algebra R S]
    [Algebra R B] (f : S →ₐ[R] B) (hf : Function.Injective f) (h : IsReduced (A ⊗[R] B)) :
    IsReduced (A ⊗[R] S) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id R A) f)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)
theorem isReduced_tensorProduct_of_forall_fg_intermediateField
    {k L S : Type*} [Field k] [Field L] [Algebra k L] [CommRing S] [Algebra k S]
    (H : ∀ F : IntermediateField k L, F.FG → IsReduced (↥F ⊗[k] S)) :
    IsReduced (L ⊗[k] S) := by
  rw [isReduced_tensorProduct_comm]
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
  obtain ⟨s, rfl⟩ := hB
  have hle : Algebra.adjoin k (s : Set L) ≤ (IntermediateField.adjoin k (s : Set L)).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin k _
  refine isReduced_tensorProduct_of_injective_right (Subalgebra.inclusion hle)
    (Subalgebra.inclusion_injective hle) ?_
  rw [isReduced_tensorProduct_comm]
  exact H _ ⟨s, rfl⟩
theorem isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional
    {F B C : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing C] [Algebra F C] [IsReduced C] [IsNoetherianRing C] :
    IsReduced (B ⊗[F] C) := by
  classical
  have : ∀ q : minimalPrimes C, (q : Ideal C).IsPrime := fun q ↦ q.2.1.1
  have : Fintype (minimalPrimes C) := (minimalPrimes.finite_of_isNoetherianRing C).fintype
  set L : minimalPrimes C → Type _ := fun q ↦ Localization.AtPrime (q : Ideal C)
  have hfac : ∀ q, IsReduced (B ⊗[F] L q) := fun q ↦ by
    let _ : Field (L q) := (minimal_prime_reduced_localization_isField C _ q.2).toField
    have : Algebra.FormallyUnramified F B := Algebra.FormallyUnramified.of_isSeparable F B
    rw [isReduced_tensorProduct_comm]
    exact Algebra.FormallyUnramified.isReduced_of_field (L q) _
  refine isReduced_tensorProduct_of_injective_right
    ((Algebra.ofId C (∀ q, L q)).restrictScalars F)
    (fun x y hxy ↦ localizationProdMap_injective C
      (funext fun q ↦ by simpa using congrFun hxy q)) ?_
  exact (isReduced_congr (Algebra.TensorProduct.piRight F F B L).toRingEquiv).2 inferInstance
theorem isReduced_tensorProduct_of_finiteDimensional
    {F B T : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (B ⊗[F] T) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun C hC ↦ ?_
  have : Algebra.FiniteType F ↥C := (Subalgebra.fg_iff_finiteType C).mp hC
  have : IsNoetherianRing ↥C := Algebra.FiniteType.isNoetherianRing F ↥C
  have : IsReduced ↥C := isReduced_of_injective C.val Subtype.val_injective
  exact isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional
theorem isReduced_tensorProduct_of_isSeparable
    {F K T : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsSeparable F K]
    [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (K ⊗[F] T) := by
  refine isReduced_tensorProduct_of_forall_fg_intermediateField fun M hM ↦ ?_
  obtain ⟨s, rfl⟩ := hM
  have : FiniteDimensional F ↥(IntermediateField.adjoin F (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  exact isReduced_tensorProduct_of_finiteDimensional
end Stacks.GeometricallyReduced.SeparableBaseChange
end
end SeparableBaseChange
section RationalFunctionReducedness
universe u v w
namespace Stacks.GeometricallyReduced.TestFields
open scoped TensorProduct
open Stacks.GeometricallyReduced.SeparableBaseChange
attribute [local instance] Algebra.TensorProduct.rightAlgebra
private theorem isReduced_tensorProduct_of_isLocalization {k T : Type*} {R A : Type w} [Field k]
    [CommRing R] [CommRing A] [CommRing T] [Algebra k R] [Algebra k A] [Algebra k T] [Algebra R A]
    [IsScalarTower k R A] (M : Submonoid R) [IsLocalization M A] (h : IsReduced (R ⊗[k] T)) :
    IsReduced (A ⊗[k] T) := by
  rw [isReduced_congr (Algebra.TensorProduct.cancelBaseChange k R A A T).symm.toRingEquiv]
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (R ⊗[k] T) M) _ h
theorem isReduced_tensorProduct_fractionRing_mvPolynomial (k : Type u) [Field k]
    (σ : Type v) (S : Type w) [CommRing S] [Algebra k S] [IsReduced S] :
    IsReduced (FractionRing (MvPolynomial σ k) ⊗[k] S) := by
  have h : IsReduced (MvPolynomial σ k ⊗[k] S) :=
    isReduced_of_injective
      ((Algebra.TensorProduct.comm k (MvPolynomial σ k) S).trans
        ((MvPolynomial.algebraTensorAlgEquiv k S).restrictScalars k)) (AlgEquiv.injective _)
  exact isReduced_tensorProduct_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) h
end Stacks.GeometricallyReduced.TestFields
end RationalFunctionReducedness
section HypersurfaceTensorEquiv
open scoped TensorProduct
namespace MvPolynomial
noncomputable def quotientSpanTensorRingEquiv (D : Type*) [CommRing D] (ι : Type*) (k : Type*)
    [CommRing k] [Algebra D k] (P : MvPolynomial ι D) :
    (MvPolynomial ι D ⧸ Ideal.span {P}) ⊗[D] k ≃+*
      MvPolynomial ι k ⧸ Ideal.span {P.map (algebraMap D k)} :=
  let e : MvPolynomial ι D ⊗[D] k ≃+* MvPolynomial ι k :=
    (Algebra.TensorProduct.comm D (MvPolynomial ι D) k).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv D k).toRingEquiv
  have hmap : Ideal.span {P.map (algebraMap D k)} =
      ((Ideal.span {P}).map
        (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k))).map (e : _ →+* _) := by
    rw [Ideal.map_map, Ideal.map_span]
    congr 1
    simp only [Set.image_singleton, Set.singleton_eq_singleton_iff]
    change _ = e (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k) P)
    simp [e, Algebra.TensorProduct.algebraMap_apply]
  (Algebra.TensorProduct.quotientTensorEquiv (R := D) D k (MvPolynomial ι D)
    (Ideal.span {P})).toRingEquiv.trans (Ideal.quotientEquiv _ _ e hmap)
end MvPolynomial
end HypersurfaceTensorEquiv
section MinpolyAbsoluteIrreducibility
section
open Polynomial TensorProduct
namespace Polynomial
variable {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]
theorem aeval_equivMvPolynomial (η : L) (f : Polynomial E[X]) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] (Bivariate.equivMvPolynomial E f) =
      aeval η f := by
  have h : (MvPolynomial.aeval ![algebraMap E[X] L X, η]).comp
      (Bivariate.equivMvPolynomial E).toAlgHom = (aeval η).restrictScalars E := by
    ext <;> simp
  exact DFunLike.congr_fun h f
variable [Module.IsTorsionFree E[X] L]
theorem aeval_equivMvPolynomial_eq_zero_iff {η : L} (hη : IsIntegral E[X] η)
    (f : MvPolynomial (Fin 2) E) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] f = 0 ↔
      Bivariate.equivMvPolynomial E (minpoly E[X] η) ∣ f := by
  obtain ⟨f, rfl⟩ := (Bivariate.equivMvPolynomial E).surjective f
  rw [aeval_equivMvPolynomial, minpoly.isIntegrallyClosed_dvd_iff hη, map_dvd_iff]
theorem irreducible_map_equivMvPolynomial_minpoly (Ω : Type*) [Field Ω] [Algebra E Ω]
    [IsDomain (L ⊗[E] Ω)] {η : L} (hη : IsIntegral E[X] η) :
    Irreducible ((Bivariate.equivMvPolynomial E (minpoly E[X] η)).map (algebraMap E Ω)) := by
  set R := Bivariate.equivMvPolynomial E (minpoly E[X] η)
  let q : MvPolynomial (Fin 2) E →ₐ[E] L := MvPolynomial.aeval ![algebraMap E[X] L X, η]
  have hker : ∀ f, q f = 0 ↔ f ∈ Ideal.span {R} := fun f =>
    (aeval_equivMvPolynomial_eq_zero_iff hη f).trans Ideal.mem_span_singleton.symm
  let q' : (MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) →ₐ[E] L :=
    Ideal.Quotient.liftₐ (Ideal.span {R}) q fun f hf => (hker f).mpr hf
  have hq' : Function.Injective q' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker f).mp ha)
  have : IsDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω) :=
    (Module.Flat.rTensor_preserves_injective_linearMap q'.toLinearMap hq').isDomain
      (Algebra.TensorProduct.map q' (AlgHom.id E Ω)).toRingHom
  let e := MvPolynomial.quotientSpanTensorRingEquiv E (Fin 2) Ω R
  have : IsDomain (MvPolynomial (Fin 2) Ω ⧸ Ideal.span {R.map (algebraMap E Ω)}) :=
    e.symm.toMulEquiv.isDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω)
  have hprime : (Ideal.span {R.map (algebraMap E Ω)}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hR : R ≠ 0 := by
    simpa [R] using minpoly.ne_zero hη
  have hne : R.map (algebraMap E Ω) ≠ 0 := fun h =>
    hR (MvPolynomial.map_injective _ (algebraMap E Ω).injective (by rw [h, map_zero]))
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible
end Polynomial
namespace Polynomial
universe u
variable {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]
theorem isDomain_tensorProduct_algebraicClosure_of_separable_root
    [hL : Algebra.IsGeometricallyIrreducible E L] (hτ : Transcendental E (algebraMap E[X] L X))
    {η : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤) {Q : E[X][X]}
    (hQ : aeval η Q = 0) (hQ' : aeval η (derivative Q) ≠ 0) :
    IsDomain (L ⊗[E] AlgebraicClosure E) := by
  set τ := algebraMap E[X] L X
  set N := IntermediateField.adjoin E {τ}
  let φ : E[X] →ₐ[E] N := aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : N)
  let : Algebra E[X] N := φ.toRingHom.toAlgebra
  have hsc : IsScalarTower.toAlgHom E E[X] L = aeval τ := by
    apply Polynomial.algHom_ext
    simp [τ]
  have h2 : ∀ p : E[X], algebraMap E[X] L p = aeval τ p := fun p => DFunLike.congr_fun hsc p
  have hcomp : ∀ p : E[X], algebraMap N L (φ p) = algebraMap E[X] L p := by
    intro p
    rw [h2, ← aeval_algebraMap_apply]
    rfl
  have : IsScalarTower E[X] N L := IsScalarTower.of_algebraMap_eq fun p => (hcomp p).symm
  have hφinj : Function.Injective (algebraMap E[X] N) := by
    intro a b hab
    have := congrArg (algebraMap N L) hab
    change algebraMap N L (φ a) = algebraMap N L (φ b) at this
    rw [hcomp, hcomp, h2, h2] at this
    exact (transcendental_iff_injective.mp hτ) this
  have hQ0 : Q ≠ 0 := fun h => hQ' (by simp [h])
  have hsepη : IsSeparable N η := by
    have hroot : aeval η (Q.map (algebraMap E[X] N)) = 0 := by
      rw [aeval_map_algebraMap, hQ]
    have hint : IsIntegral N η :=
      (IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff hφinj).mpr hQ0, hroot⟩)
    obtain ⟨h, hh⟩ := minpoly.dvd N η hroot
    have h1 : aeval η (derivative (Q.map (algebraMap E[X] N))) ≠ 0 := by
      rwa [derivative_map, aeval_map_algebraMap]
    rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
    have h2 : derivative (minpoly N η) ≠ 0 := fun h0 => h1 (by rw [h0, map_zero, zero_mul])
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr h2
  have htop : IntermediateField.adjoin N {η} = ⊤ := by
    apply IntermediateField.restrictScalars_injective E
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen,
      Set.singleton_union]
  have hsepL : Algebra.IsSeparable N L := by
    have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable N L).mpr hsepη
    rw [htop] at h
    exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv
  have hind : AlgebraicIndependent E ((↑) : ({τ} : Set L) → L) :=
    algebraicIndependent_unique_type_iff.mpr hτ
  let e : FractionRing (MvPolynomial (({τ} : Set L) : Type u) E) ≃ₐ[E] N :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [Subtype.range_coe]))
  have hNR : IsReduced (N ⊗[E] AlgebraicClosure E) :=
    (isReduced_congr (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).toRingEquiv).2
      (Stacks.GeometricallyReduced.TestFields.isReduced_tensorProduct_fractionRing_mvPolynomial
        E (({τ} : Set L) : Type u) (AlgebraicClosure E))
  have hLR : IsReduced (L ⊗[E] AlgebraicClosure E) := by
    rw [isReduced_congr
      (Algebra.TensorProduct.cancelBaseChange E N L L (AlgebraicClosure E)).symm.toRingEquiv]
    exact Stacks.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
  have hbot : (⊥ : Ideal (L ⊗[E] AlgebraicClosure E)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hLR]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct E
        L).mp hL _)
  exact .of_bot_isPrime _
end Polynomial
end
end MinpolyAbsoluteIrreducibility
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct
namespace Polynomial
open scoped TensorProduct
theorem irreducible_map_fractionRing_mvPolynomial
    (k : Type*) [Field k] (ι : Type*) {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (FractionRing (MvPolynomial ι k)))) := by
  classical
  let N := FractionRing (MvPolynomial ι k)
  letI : Fact (Irreducible f) := ⟨hf⟩
  haveI : IsDomain (AdjoinRoot f ⊗[k] N) :=
    finite_separableClosure_kernel_aux_domain k ι (AdjoinRoot f)
  haveI : IsDomain (N ⊗[k] AdjoinRoot f) :=
    (Algebra.TensorProduct.comm k N (AdjoinRoot f)).toMulEquiv.isDomain
      (AdjoinRoot f ⊗[k] N)
  let q : (N ⊗[k] k)[X] :=
    f.map (Algebra.TensorProduct.includeRight : k →ₐ[k] N ⊗[k] k).toRingHom
  let e : N ⊗[k] k ≃ₐ[N] N := Algebra.TensorProduct.rid k N N
  have hmap : q.map e.toRingHom = f.map (algebraMap k N) := by
    dsimp only [q]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [e, Algebra.TensorProduct.includeRight_apply, Algebra.smul_def]
  let e1 : N ⊗[k] AdjoinRoot f ≃ₐ[N] AdjoinRoot q :=
    AdjoinRoot.tensorAlgEquiv (R := k) (S := k) (T := N) f q rfl
  let e2 : AdjoinRoot q ≃ₐ[N] AdjoinRoot (f.map (algebraMap k N)) :=
    AdjoinRoot.mapAlgEquiv e q _ (Associated.of_eq hmap)
  haveI : IsDomain (AdjoinRoot (f.map (algebraMap k N))) :=
    (e1.trans e2).symm.toMulEquiv.isDomain (N ⊗[k] AdjoinRoot f)
  have hprime : (Ideal.span {f.map (algebraMap k N)} : Ideal N[X]).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      (inferInstanceAs (IsDomain (AdjoinRoot (f.map (algebraMap k N)))))
  have hne : f.map (algebraMap k N) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k N).injective).mpr hf.ne_zero
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible
theorem irreducible_map_adjoin_of_algebraicIndependent
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} {r : ι → L} (hr : AlgebraicIndependent k r)
    {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (IntermediateField.adjoin k (Set.range r)))) := by
  let N := FractionRing (MvPolynomial ι k)
  let e : N ≃ₐ[k] IntermediateField.adjoin k (Set.range r) := hr.aevalEquivField
  have hmap : (f.map (algebraMap k N)).map e.toRingHom =
      f.map (algebraMap k (IntermediateField.adjoin k (Set.range r))) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact congrArg
      (fun z : IntermediateField.adjoin k (Set.range r) => (z : L)) (e.commutes x)
  rw [← hmap]
  exact (irreducible_map_fractionRing_mvPolynomial k ι hf).map (Polynomial.mapAlgEquiv e)
end Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace ProfiniteDomain.GenericLine
theorem coordinate_field_eq
    {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
    [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
    [IsScalarTower k K L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → K) (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0)) :
    (IntermediateField.adjoin E {algebraMap K L (t 0)}).restrictScalars k =
      IntermediateField.adjoin k
        (Set.range (algebraMap K L ∘ t) ∪
          Set.range (fun q : Fin n × Fin 2 =>
            algebraMap E L (p q.1 q.2.castSucc))) := by
  classical
  let τ := algebraMap K L (t 0)
  let N := IntermediateField.adjoin E {τ}
  let D := IntermediateField.adjoin k
    (Set.range (algebraMap K L ∘ t) ∪
      Set.range (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
  have htD (i : Fin (n + 1)) : algebraMap K L (t i) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_left _ ⟨i, rfl⟩)
  have hrD (q : Fin n × Fin 2) : algebraMap E L (p q.1 q.2.castSucc) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_right _ ⟨q, rfl⟩)
  have hp0 (i : Fin n) : p i 0 ≠ 0 := by
    intro h
    have hX : (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (Fin n × Fin 3) k) = 0 :=
      hpind (by simp [h])
    exact MvPolynomial.X_ne_zero (i, (0 : Fin 3)) hX
  have hpD (q : Fin n × Fin 3) : algebraMap E L (p q.1 q.2) ∈ D := by
    rcases q with ⟨i, j⟩
    fin_cases j
    · exact hrD (i, 0)
    · exact hrD (i, 1)
    · have heq : algebraMap E L (p i 2) =
          algebraMap K L (t i.succ) * algebraMap E L (p i 0) -
            algebraMap E L (p i 1) * τ := by
        rw [hrel]
        dsimp only [τ]
        ring
      change algebraMap E L (p i 2) ∈ D
      rw [heq]
      exact D.sub_mem (D.mul_mem (htD i.succ) (hrD (i, 0)))
        (D.mul_mem (hrD (i, 1)) (htD 0))
  have hE : ∀ e : E, algebraMap E L e ∈ D := by
    have hp_le : IntermediateField.adjoin k
        (Set.range (algebraMap E L ∘ (fun q : Fin n × Fin 3 => p q.1 q.2))) ≤ D :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hpD q)
    intro e
    have he : e ∈ IntermediateField.adjoin k
        (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) :=
      hpgen ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom k E L e ∈
        (IntermediateField.adjoin k
          (Set.range fun q : Fin n × Fin 3 => p q.1 q.2)).map
            (IsScalarTower.toAlgHom k E L) := ⟨e, he, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
    exact hp_le hmap
  have hτN : τ ∈ N := IntermediateField.mem_adjoin_simple_self E τ
  have htN (i : Fin (n + 1)) : algebraMap K L (t i) ∈ N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hτN
    · have h0 : algebraMap E L (p j 0) ≠ 0 := fun h =>
        hp0 j ((algebraMap E L).injective (h.trans (map_zero _).symm))
      have heq : algebraMap K L (t j.succ) =
          (algebraMap E L (p j 2) + algebraMap E L (p j 1) * τ) /
            algebraMap E L (p j 0) :=
        (eq_div_iff h0).mpr (hrel j)
      rw [heq]
      exact N.div_mem
        (N.add_mem (N.algebraMap_mem (p j 2))
          (N.mul_mem (N.algebraMap_mem (p j 1)) hτN))
        (N.algebraMap_mem (p j 0))
  change N.restrictScalars k = D
  refine le_antisymm ?_ ?_
  · have hND : N.toSubfield ≤ D.toSubfield :=
      IntermediateField.adjoin_le_subfield E {τ}
        (by rintro _ ⟨e, rfl⟩; exact hE e)
        (Set.singleton_subset_iff.mpr (htD 0))
    exact fun z hz => hND hz
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨q, rfl⟩)
    · exact htN i
    · exact N.algebraMap_mem (p q.1 q.2.castSucc)
end ProfiniteDomain.GenericLine
namespace ProfiniteDomain.GenericLine
open Polynomial
theorem adjoin_parameters_restrictScalars
    {k M L : Type*} [Field k] [Field M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    {ι : Type*} {t : ι → M}
    (ht : IntermediateField.adjoin k (Set.range t) = ⊤) (T : Set L) :
    IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T) =
      (IntermediateField.adjoin M T).restrictScalars k := by
  set D := IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T)
  refine le_antisymm ?_ fun z hz => ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hT)
    · exact IntermediateField.algebraMap_mem _ (t i)
    · exact IntermediateField.subset_adjoin M T hT
  · have hM : ∀ e : M, algebraMap M L e ∈ D := by
      intro e
      have he : e ∈ IntermediateField.adjoin k (Set.range t) :=
        ht ▸ IntermediateField.mem_top
      have hmap : IsScalarTower.toAlgHom k M L e ∈
          (IntermediateField.adjoin k (Set.range t)).map
            (IsScalarTower.toAlgHom k M L) := ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
      exact IntermediateField.adjoin.mono k _ _ Set.subset_union_left hmap
    have hle : (IntermediateField.adjoin M T).toSubfield ≤ D.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨e, rfl⟩ | hT)
      · exact hM e
      · exact IntermediateField.subset_adjoin k _ (Set.mem_union_right _ hT)
    exact hle hz
theorem eval_genericLinePolynomialCoordinates
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} {t : Fin (n + 1) → M} {p : Fin n → Fin 3 → E}
    (hp : ∀ i, p i 0 ≠ 0)
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (f : MvPolynomial (Fin (n + 1)) k) :
    aeval (algebraMap M L (t 0))
        (MvPolynomial.aeval (genericLinePolynomialCoordinates p) f) =
      algebraMap M L (MvPolynomial.aeval t f) := by
  have key :
      ((aeval (algebraMap M L (t 0))).restrictScalars k).comp
          (MvPolynomial.aeval (genericLinePolynomialCoordinates p)) =
        (IsScalarTower.toAlgHom k M L).comp (MvPolynomial.aeval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [genericLinePolynomialCoordinates]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X,
        genericLinePolynomialCoordinates, Fin.cons_succ, AlgHom.restrictScalars_apply,
        map_add, map_mul, aeval_C, aeval_X, IsScalarTower.coe_toAlgHom', map_div₀]
      rw [div_mul_eq_mul_div, ← add_div,
        div_eq_iff ((map_ne_zero_iff _ (algebraMap E L).injective).mpr (hp j)), hrel j]
  exact DFunLike.congr_fun key f
theorem genericLine_wholePolynomial_irreducible
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → M) (p : Fin n → Fin 3 → E)
    (htgen : IntermediateField.adjoin k (Set.range t) = ⊤)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrind : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (hτ : Transcendental E (algebraMap M L (t 0)))
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hPi : Irreducible (P.map (MvPolynomial.aeval t).toRingHom)) :
    Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) := by
  classical
  let τ := algebraMap M L (t 0)
  let r : Fin n × Fin 2 → L := fun q => algebraMap E L (p q.1 q.2.castSucc)
  let N := IntermediateField.adjoin M (Set.range r)
  let S := IntermediateField.adjoin E {τ}
  have hN :
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) =
        N.restrictScalars k :=
    adjoin_parameters_restrictScalars htgen (Set.range r)
  have hS : S.restrictScalars k =
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) :=
    coordinate_field_eq t p hpind hpgen hrel
  have hmem (z : L) : z ∈ N ↔ z ∈ S := by
    change z ∈ N.restrictScalars k ↔ z ∈ S.restrictScalars k
    rw [← hN, hS]
  let e : N ≃+* S :=
    { toFun := fun z => ⟨z, (hmem z).mp z.property⟩
      invFun := fun z => ⟨z, (hmem z).mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let φ : E[X] →ₐ[E] S :=
    aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : S)
  have hφ (f : E[X]) : algebraMap S L (φ f) = aeval τ f := by
    rw [← aeval_algebraMap_apply]
    rfl
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply transcendental_iff_injective.mp hτ
    have h := congrArg (algebraMap S L) hab
    rwa [hφ, hφ] at h
  let Q := P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom
  let f := P.map (MvPolynomial.aeval t).toRingHom
  have hi : Irreducible (f.map (algebraMap M N)) :=
    Polynomial.irreducible_map_adjoin_of_algebraicIndependent hrind hPi
  have hmap : Q.map φ.toRingHom = (f.map (algebraMap M N)).map e.toRingHom := by
    apply Polynomial.map_injective (algebraMap S L) (algebraMap S L).injective
    simp only [Q, f, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    change algebraMap S L
        (φ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a)) =
      algebraMap S L (e (algebraMap M N (MvPolynomial.aeval t a)))
    rw [hφ]
    change aeval τ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a) =
      algebraMap M L (MvPolynomial.aeval t a)
    exact eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel a
  apply (hPm.map _).isPrimitive.irreducible_of_irreducible_map_of_injective hφinj
  rw [hmap]
  exact hi.map (Polynomial.mapEquiv e)
end ProfiniteDomain.GenericLine
namespace Polynomial
universe u
theorem eq_minpoly_of_irreducible_monic_integrallyClosed
    {R A : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    {p : R[X]} {y : A} (hi : Irreducible p) (hm : p.Monic)
    (hy : aeval y p = 0) : p = minpoly R y := by
  have hint : IsIntegral R y := ⟨p, hm, hy⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hy
  exact eq_of_monic_of_associated hm (minpoly.monic hint) <|
    mul_one (minpoly R y) ▸ hq.symm ▸ Associated.mul_left _
      (associated_one_iff_isUnit.2 <|
        (hi.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit R y))
theorem absolutelyIrreducible_of_whole_monic_separable_root
    {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
    [IsScalarTower E E[X] L] [Module.IsTorsionFree E[X] L]
    [Algebra.IsGeometricallyIrreducible E L]
    (hτ : Transcendental E (algebraMap E[X] L X))
    {y : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, y} = ⊤)
    {Q : E[X][X]} (hi : Irreducible Q) (hm : Q.Monic)
    (hy : aeval y Q = 0) (hsep : aeval y (derivative Q) ≠ 0) :
    Irreducible ((Bivariate.equivMvPolynomial E Q).map
      (algebraMap E (AlgebraicClosure E))) := by
  haveI : IsDomain (L ⊗[E] AlgebraicClosure E) :=
    isDomain_tensorProduct_algebraicClosure_of_separable_root hτ hgen hy hsep
  rw [eq_minpoly_of_irreducible_monic_integrallyClosed hi hm hy]
  exact irreducible_map_equivMvPolynomial_minpoly (AlgebraicClosure E) ⟨Q, hm, hy⟩
end Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace ProfiniteDomain.GenericLine
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}
def coordinatesInAdjoin (t : ι → K) :
    ι → IntermediateField.adjoin k (Set.range t) :=
  fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
theorem coordinatesInAdjoin_generate (t : ι → K) :
    IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t)) = ⊤ := by
  let M := IntermediateField.adjoin k (Set.range t)
  let N := IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t))
  have hmap : N.map M.val = M := by
    dsimp only [N]
    rw [IntermediateField.adjoin_map]
    have hrange : M.val '' Set.range (coordinatesInAdjoin (k := k) t) = Set.range t := by
      ext x
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨coordinatesInAdjoin (k := k) t i, ⟨i, rfl⟩, rfl⟩
    rw [hrange]
  refine top_le_iff.mp fun z _ => ?_
  have hz : (z : K) ∈ N.map M.val := hmap.symm ▸ z.property
  obtain ⟨w, hw, hweq⟩ := hz
  have hwz : w = z := Subtype.ext hweq
  exact hwz ▸ hw
theorem primitive_polynomial_irreducible_over_coordinateField
    (t : ι → K) (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial ι k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) :
    Irreducible (P.map
      (MvPolynomial.aeval (coordinatesInAdjoin (k := k) t)).toRingHom) := by
  classical
  let R := MvPolynomial ι k
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : ι → M := coordinatesInAdjoin (k := k) t
  letI : Algebra R M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R, (algebraMap R M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  haveI : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).mpr hinj
  haveI : IsFractionRing R M := by
    refine IsFractionRing.of_field R M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  letI : Algebra R K := ((algebraMap M K).comp (algebraMap R M)).toAlgebra
  haveI : IsScalarTower R M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R K :=
    RingHom.ext fun f => (hval f).symm
  haveI : Module.IsTorsionFree R K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hroot : aeval y P = 0 := by
    rw [aeval_def, ← hAeq]
    exact (hker P).mpr dvd_rfl
  have hint : IsIntegral R y := ⟨P, hP, hroot⟩
  have hPdiv : P ∣ minpoly R y := (hker _).mp (by
    rw [hAeq, ← aeval_def, minpoly.aeval])
  have hminDiv : minpoly R y ∣ P := minpoly.isIntegrallyClosed_dvd hint hroot
  have hmin : P = minpoly R y :=
    Polynomial.eq_of_monic_of_associated hP (minpoly.monic hint)
      (associated_of_dvd_dvd hPdiv hminDiv)
  have hintM : IsIntegral M y := ⟨P.map (algebraMap R M), hP.map _, by
    rw [eval₂_map]
    exact hroot⟩
  change Irreducible (P.map (algebraMap R M))
  rw [hmin, ← minpoly.isIntegrallyClosed_eq_field_fractions' M hint]
  exact minpoly.irreducible hintM
end ProfiniteDomain.GenericLine
namespace ProfiniteDomain.GenericLine
universe u
open Polynomial
variable {k K E L : Type u} [Field k] [Field K] [Field E] [Field L]
  [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
  [IsScalarTower k K L] [IsScalarTower k E L]
theorem primitive_adjoin_top_of_image_subset
    {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {T : Set L}
    (hST : algebraMap K L '' S ⊆ IntermediateField.adjoin E T) :
    IntermediateField.adjoin E T = ⊤ := by
  refine top_le_iff.mp (h.symm.trans_le ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin k S := hS ▸ IntermediateField.mem_top
  have hmap : IsScalarTower.toAlgHom k K L z ∈
      (IntermediateField.adjoin k S).map (IsScalarTower.toAlgHom k K L) := ⟨z, hz, rfl⟩
  rw [IntermediateField.adjoin_map] at hmap
  have hle : IntermediateField.adjoin k (IsScalarTower.toAlgHom k K L '' S) ≤
      (IntermediateField.adjoin E T).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    exact hST
  exact hle hmap
theorem primitive_adjoin_pair_top_of_coordinates
    {n : ℕ} {t : Fin n → K} {y : K}
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {τ : L}
    (hτ : ∀ i, ∃ q : E[X], algebraMap K L (t i) = aeval τ q) :
    IntermediateField.adjoin E {τ, algebraMap K L y} = ⊤ := by
  refine primitive_adjoin_top_of_image_subset hgen hLgen ?_
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨i, rfl⟩ | hw
  · obtain ⟨q, hq⟩ := hτ i
    rw [hq]
    exact IntermediateField.algebra_adjoin_le_adjoin E _
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Polynomial.aeval_mem_adjoin_singleton E τ))
  · rw [Set.mem_singleton_iff.mp hw]
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ rfl)
theorem genericLine_absolutelyIrreducible_of_primitive_model
    [Algebra.IsGeometricallyIrreducible E L]
    {n : ℕ} (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤)
    (hrind : AlgebraicIndependent K
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0))
    (hτ : Transcendental E (algebraMap K L (t 0))) :
    Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))) := by
  classical
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : Fin (n + 1) → M := coordinatesInAdjoin (k := k) t
  have hrindM : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) :=
    AlgebraicIndependent.restrictScalars (R := M) (algebraMap M K).injective hrind
  have hQi : Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) :=
    genericLine_wholePolynomial_irreducible tM p
      (coordinatesInAdjoin_generate (k := k) t) hpind hpgen hrindM
      hrel hτ P hPm
      (primitive_polynomial_irreducible_over_coordinateField t ht hPm hker)
  let τ := algebraMap K L (t 0)
  let η := algebraMap K L y
  letI : Algebra E[X] L := (Polynomial.aeval τ).toRingHom.toAlgebra
  have hτX : algebraMap E[X] L X = τ := by simp [RingHom.algebraMap_toAlgebra]
  haveI : IsScalarTower E E[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  let Λ : Fin (n + 1) → E[X] := genericLinePolynomialCoordinates p
  have hΛ : ∀ f : MvPolynomial (Fin (n + 1)) k,
      aeval τ (MvPolynomial.aeval Λ f) = algebraMap K L (MvPolynomial.aeval t f) :=
    eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel
  have hev : ∀ f : Polynomial (MvPolynomial (Fin (n + 1)) k),
      aeval η (f.map (MvPolynomial.aeval Λ).toRingHom) =
        algebraMap K L (eval₂ (MvPolynomial.aeval t).toRingHom y f) := by
    intro f
    rw [aeval_def, eval₂_map, hom_eval₂]
    congr 1
    exact RingHom.ext hΛ
  let Q := P.map (MvPolynomial.aeval Λ).toRingHom
  have hQ : aeval η Q = 0 := by
    rw [hev, (hker P).mpr dvd_rfl, map_zero]
  have hQ' : aeval η (derivative Q) ≠ 0 := by
    rw [derivative_map, hev]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hder
  have hgenL : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤ := by
    rw [hτX]
    exact primitive_adjoin_pair_top_of_coordinates hgen hLgen fun i =>
      ⟨Λ i, by simpa using (hΛ (MvPolynomial.X i)).symm⟩
  haveI : Module.IsTorsionFree E[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact transcendental_iff_injective.mp hτ
  have hτ' : Transcendental E (algebraMap E[X] L X) := by
    rw [hτX]
    exact hτ
  exact Polynomial.absolutelyIrreducible_of_whole_monic_separable_root
    hτ' hgenL hQi (hPm.map _) hQ hQ'
end ProfiniteDomain.GenericLine
namespace ProfiniteDomain.PointBounds
open Polynomial ProfiniteDomain.GenericLine
universe u
noncomputable section
theorem exists_generic_plane_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  classical
  have hfg : (⊤ : IntermediateField k K).FG :=
    IntermediateField.fg_def.mpr ⟨_, (Set.finite_range t).union (Set.finite_singleton y), hgen⟩
  let idx : Option (Fin n ⊕ PEmpty.{u+1}) → Fin (n + 1) :=
    fun o => o.elim 0 (Sum.elim Fin.succ PEmpty.elim)
  let back : Fin (n + 1) → Option (Fin n ⊕ PEmpty.{u+1}) :=
    Fin.cases none (fun i => some (Sum.inl i))
  have hleft : Function.LeftInverse back idx := by
    intro o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  let tail : Fin n → K := fun j => t j.succ
  let w : PEmpty.{u+1} → K := PEmpty.elim
  have hind : AlgebraicIndependent k
      (fun o : Option (Fin n ⊕ PEmpty.{u+1}) => o.elim (t 0) (Sum.elim tail w)) := by
    convert ht.comp idx hleft.injective using 1
    funext o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hgeo, hLgen, hfree,
    hparam, _, hrel⟩ :=
    Algebra.exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence
      k K hfg n (t 0) tail w hind
  have hτ : Transcendental E (algebraMap K L (t 0)) := hfree.transcendental none
  exact ⟨E, inferInstance, inferInstance, p, hpind, hpgen,
    genericLine_absolutelyIrreducible_of_primitive_model t ht y P hP hker hder hgen
      p hpind hpgen hLgen hparam hrel hτ⟩
end
end ProfiniteDomain.PointBounds

end
section
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R : Type} [CommRing R]
abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
abbrev maximal (m : MaximalSpectrum R) := IsLocalRing.maximalIdeal (Stalk m)
abbrev Completed (m : MaximalSpectrum R) := AdicCompletion (maximal m) (Stalk m)
noncomputable def stageEquiv (m : MaximalSpectrum R) (n : ℕ) :
    (R ⧸ m.1 ^ n) ≃+* (Stalk m ⧸ maximal m ^ n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 (Stalk m) n).toRingEquiv
theorem stageEquiv_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b)
    (z : R ⧸ m.1 ^ b) :
    Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b z) =
      stageEquiv m a (Ideal.Quotient.factorPow m.1 h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl
theorem eval_natural {A : Type*} [CommRing A] (I : Ideal A) {a b : ℕ} (h : a ≤ b)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) =
      AdicCompletion.evalₐ I a x := by
  have hk (n : ℕ) : I^n • (⊤ : Ideal A) ≤ I^n := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hk b),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hk a)]
  have hx := x.property h
  change Submodule.mapQ _ _ LinearMap.id _ (x.val b) = x.val a at hx
  change Ideal.Quotient.factorPow I h (Submodule.factor (hk b) (x.val b)) =
    Submodule.factor (hk a) (x.val a)
  rw [← hx]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
  rw [← hr]
  rfl
noncomputable def stageValue (m : MaximalSpectrum R) (n : ℕ) (x : Completed m) : R ⧸ m.1 ^ n :=
  (stageEquiv m n).symm (AdicCompletion.evalₐ (maximal m) n x)
theorem stageValue_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) (x : Completed m) :
    Ideal.Quotient.factorPow m.1 h (stageValue m b x) = stageValue m a x := by
  apply (stageEquiv m a).injective
  rw [← stageEquiv_natural m h]
  simpa [stageValue] using eval_natural (maximal m) h x
variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
def powerIdeal (m : MaximalSpectrum R) (n : ℕ) : FinIdeal R :=
  letI := hres m
  ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
def readFinite (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 :=
  (Pi.evalRingHom (fun J : FinIdeal R => R ⧸ J.1) I).comp (profCompl R).subtype
noncomputable def localStage (m : MaximalSpectrum R) (n : ℕ) :
    profCompl R →+* (Stalk m ⧸ maximal m ^ n) :=
  (stageEquiv m n).toRingHom.comp (readFinite (powerIdeal hres m n))
theorem localStage_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximal m) h).comp (localStage hres m b) = localStage hres m a := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b (x.val (powerIdeal hres m b))) =
    stageEquiv m a (x.val (powerIdeal hres m a))
  exact (stageEquiv_natural m h (x.val (powerIdeal hres m b))).trans
    (congrArg (stageEquiv m a) (x.property (powerIdeal hres m b) (powerIdeal hres m a)
      (Ideal.pow_le_pow_right h)))
noncomputable def toProduct : profCompl R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m => AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h)
theorem stageValue_toProduct (m : MaximalSpectrum R) (n : ℕ) (x : profCompl R) :
    stageValue m n (toProduct hres x m) = x.val (powerIdeal hres m n) := by
  change (stageEquiv m n).symm (AdicCompletion.evalₐ _ _ (AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h) x)) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact (stageEquiv m n).symm_apply_apply _
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
theorem finite_quotient_power_cover {R : Type} [CommRing R] (I : FinIdeal R) :
    ∃ (n : ℕ) (m : MaximalSpectrum (R ⧸ I.1) → MaximalSpectrum R),
      (⨅ j, (m j).1 ^ n) ≤ I.1 := by
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  let q : R →+* Q := Ideal.Quotient.mk I.1
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let m (j : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨j.1.comap q, Ideal.comap_isMaximal_of_surjective q hq⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q)
  refine ⟨n, m, ?_⟩
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h : q x ∈ ⨅ j : MaximalSpectrum Q, j.1 ^ n := by
    apply Ideal.mem_iInf.mpr
    intro j
    have hj := Ideal.mem_map_of_mem q (Ideal.mem_iInf.mp hx j)
    change q x ∈ Ideal.map q ((j.1.comap q) ^ n) at hj
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective q hq] at hj
  rw [← IsArtinianRing.nilradical_pow_eq_iInf Q n, hn] at h
  exact h
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
theorem lift_of_finite_approximation {R T : Type} [CommRing R]
    (J : T → FinIdeal R) (v : (i : T) → R ⧸ (J i).1)
    (approx : ∀ s : Finset T, ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (J i).1 r = v i) :
    ∃ x : profCompl R, ∀ i, x.val (J i) = v i := by
  classical
  choose a ha using approx
  let β : FinIdeal R ⊕ T → Type := Sum.elim (fun I => R ⧸ I.1) (fun _ => PUnit)
  have (i : FinIdeal R ⊕ T) : Finite (β i) := by
    cases i with
    | inl I => exact I.prop
    | inr t => exact inferInstanceAs (Finite PUnit)
  let g (s : Finset (FinIdeal R ⊕ T)) : (i : FinIdeal R ⊕ T) → β i
    | .inl I => Ideal.Quotient.mk I.1 (a s.toRight)
    | .inr _ => PUnit.unit
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let x (I : FinIdeal R) : R ⧸ I.1 := χ (.inl I)
  have hx (I K : FinIdeal R) (hle : I.1 ≤ K.1) : Ideal.Quotient.factor hle (x I) = x K := by
    obtain ⟨t, _, ht⟩ := hχ {Sum.inl I, Sum.inl K}
    change Ideal.Quotient.factor hle (χ (.inl I)) = χ (.inl K)
    rw [ht _ (by simp), ht _ (by simp)]
    rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨t, hst, ht⟩ := hχ {Sum.inl (J i), Sum.inr i}
  change χ (.inl (J i)) = v i
  rw [ht _ (by simp)]
  exact ha _ i (Finset.mem_toRight.mpr (hst (by simp)))
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
theorem finite_power_approximation {R : Type} [CommRing R]
    (v : (m : MaximalSpectrum R) → (n : ℕ) → R ⧸ m.1 ^ n)
    (hv : ∀ (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b),
      Ideal.Quotient.factorPow m.1 h (v m b) = v m a)
    (s : Finset (MaximalSpectrum R × ℕ)) :
    ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (p.1.1 ^ p.2) r = v p.1 p.2 := by
  classical
  let T := s.image Prod.fst
  let N := s.sup Prod.snd
  let J (m : T) : Ideal R := m.val.1 ^ N
  have hcop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (i.val.isCoprime_of_ne (Subtype.val_injective.ne hij)).pow
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hcop (fun m => v m.val N)
  refine ⟨r, ?_⟩
  intro p hp
  have hm : p.1 ∈ T := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hn : p.2 ≤ N := Finset.le_sup (f := Prod.snd) hp
  have htop : Ideal.Quotient.mk (p.1.1 ^ N) r = v p.1 N := hr ⟨p.1, hm⟩
  exact (congrArg (Ideal.Quotient.factorPow p.1.1 hn) htop).trans (hv _ hn)
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
theorem toProduct_injective : Function.Injective (toProduct hres) := by
  classical
  intro x y h
  have hs (m : MaximalSpectrum R) (n : ℕ) :
      x.val (powerIdeal hres m n) = y.val (powerIdeal hres m n) := by
    change @Eq (R ⧸ m.1 ^ n) _ _
    exact (stageValue_toProduct hres m n x).symm.trans
      ((congrArg (stageValue m n) (congrFun h m)).trans (stageValue_toProduct hres m n y))
  apply Subtype.ext
  funext I
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  obtain ⟨n, m, hbelow⟩ := finite_quotient_power_cover I
  let F (j : MaximalSpectrum Q) : Ideal R := (m j).1 ^ n
  let : ∀ j : MaximalSpectrum Q, Finite (R ⧸ F j) := fun j => (powerIdeal hres (m j) n).prop
  let U : FinIdeal R := ⟨⨅ j, F j,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  have hU : x.val U = y.val U := by
    apply Ideal.quotientInfToPiQuotient_inj F
    funext j
    let J := powerIdeal hres (m j) n
    have hj : U.1 ≤ J.1 := iInf_le F j
    have hf (z : R ⧸ U.1) :
        Ideal.quotientInfToPiQuotient F z j = Ideal.Quotient.factor hj z := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [hf, hf, x.property U J hj, y.property U J hj]
    exact hs (m j) n
  exact (x.property U I hbelow).symm.trans ((congrArg (Ideal.Quotient.factor hbelow) hU).trans
    (y.property U I hbelow))
theorem toProduct_surjective : Function.Surjective (toProduct hres) := by
  intro y
  let J (p : MaximalSpectrum R × ℕ) := powerIdeal hres p.1 p.2
  let v (p : MaximalSpectrum R × ℕ) : R ⧸ (J p).1 := stageValue p.1 p.2 (y p.1)
  have happ (s : Finset (MaximalSpectrum R × ℕ)) :
      ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (J p).1 r = v p :=
    finite_power_approximation (fun m n => stageValue m n (y m))
      (fun m _ _ h => stageValue_natural m h (y m)) s
  obtain ⟨x, hx⟩ := lift_of_finite_approximation J v happ
  refine ⟨x, ?_⟩
  funext m
  apply AdicCompletion.ext_evalₐ
  intro n
  apply (stageEquiv m n).symm.injective
  change stageValue m n (toProduct hres x m) = stageValue m n (y m)
  rw [stageValue_toProduct]
  exact hx (m, n)
noncomputable def profiniteEquivCompletedStalks :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m :=
  RingEquiv.ofBijective (toProduct hres) ⟨toProduct_injective hres, toProduct_surjective hres⟩
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
variable {R : Type} [CommRing R] [IsNoetherianRing R]
noncomputable def closedResidueEquiv (m : MaximalSpectrum R) :
    (R ⧸ m.1) ≃+* IsLocalRing.ResidueField (Completed m) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal m.1 (Stalk m)).trans
    (RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap (Stalk m) (Completed m)))
      (AdicCompletion.residueField_map_bijective (Stalk m)))
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Arithmetic
theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]
theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective
end ProfiniteDomain.Arithmetic
namespace ProfiniteDomain.LocalFactors
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e
theorem local_idempotent_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · left
    have hc := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub
    simpa using hc
variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1
@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]
theorem coordinate_other {i k : ι} (h : k ≠ i) : coordinate R i k = 0 := by
  classical simp [coordinate, h]
theorem coordinate_idempotent (i : ι) : IsIdempotentElem (coordinate R i) := by
  classical
  change Pi.single i (1 : R i) * Pi.single i 1 = Pi.single i 1
  rw [← Pi.single_mul, one_mul]
variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]
theorem coordinate_nonzero (i : ι) : coordinate R i ≠ 0 := by
  intro h
  simpa using congrFun h i
theorem coordinate_primitive (i : ι) : Primitive (coordinate R i) := by
  classical
  refine ⟨coordinate_nonzero R i, coordinate_idempotent R i, ?_⟩
  intro f hf h
  have hsingle : Pi.single i (f i) = f := by
    simpa [coordinate] using ((Pi.single_mul_left (f := f) (i := i) (1 : R i)).trans h)
  have hi : IsIdempotentElem (f i) := congrFun hf.eq i
  rcases local_idempotent_zero_or_one hi with hz | ho
  · exact Or.inl (by simpa [hz] using hsingle.symm)
  · exact Or.inr (by simpa [ho, coordinate] using hsingle.symm)
theorem primitive_iff_coordinate (e : ∀ i, R i) :
    Primitive e ↔ ∃ i, e = coordinate R i := by
  classical
  constructor
  · rintro ⟨hne, he, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hoi : e i = 1 :=
      (local_idempotent_zero_or_one (show IsIdempotentElem (e i) from congrFun he.eq i)).resolve_left hi
    have hfix : e * coordinate R i = coordinate R i := by
      simpa [coordinate, hoi] using (Pi.single_mul_right (f := e) (i := i) (1 : R i)).symm
    exact ⟨i, ((hmin _ (coordinate_idempotent R i) hfix).resolve_left (coordinate_nonzero R i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact coordinate_primitive R i
theorem coordinate_injective : Function.Injective (coordinate R) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  rw [coordinate_same, coordinate_other R hne] at h'
  exact one_ne_zero h'
noncomputable def coordinateEquiv : ι ≃ {e : ∀ i, R i // Primitive e} :=
  Equiv.ofBijective (fun i => ⟨coordinate R i, coordinate_primitive R i⟩)
    ⟨fun _ _ h => coordinate_injective R (congrArg Subtype.val h), by
      intro e
      obtain ⟨i, hi⟩ := (primitive_iff_coordinate R e.val).mp e.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩
section Transport
variable {A B : Type*} [CommRing A] [CommRing B]
theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)
def primitiveEquiv (f : A ≃+* B) : {e : A // Primitive e} ≃ {e : B // Primitive e} where
  toFun e := ⟨f e.val, e.property.map f⟩
  invFun e := ⟨f.symm e.val, e.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
end Transport
variable (φ : (∀ i, R i) ≃+* (∀ j, S j))
noncomputable def indexEquiv : ι ≃ κ :=
  (coordinateEquiv R).trans ((primitiveEquiv φ).trans (coordinateEquiv S).symm)
theorem map_coordinate (i : ι) :
    φ (coordinate R i) = coordinate S (indexEquiv R S φ i) :=
  congrArg Subtype.val ((coordinateEquiv S).apply_symm_apply
    (primitiveEquiv φ (coordinateEquiv R i))).symm
section Factor
omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
open Classical in
theorem eval_single {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) (x : ∀ i, R i) :
    φ (Pi.single i (x i)) j = φ x j := by
  have heq : Pi.single i (x i) = coordinate R i * x := by
    simpa [coordinate] using (Pi.single_mul_left (f := x) (i := i) (1 : R i))
  simp [heq, map_mul, h]
noncomputable def factorEquivOfCoordinate {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) : R i ≃+* S j := by
  classical
  have hh : φ.symm (coordinate S j) = coordinate R i := by rw [← h, φ.symm_apply_apply]
  refine
    { toFun := fun a => φ (Pi.single i a) j
      invFun := fun b => φ.symm (Pi.single j b) i
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  · intro a
    simpa using eval_single S R φ.symm hh (φ (Pi.single i a))
  · intro b
    simpa using eval_single R S φ h (φ.symm (Pi.single j b))
  · intro a b
    simp [Pi.single_mul, map_mul]
  · intro a b
    simp [Pi.single_add, map_add]
noncomputable def factorEquiv (i : ι) : R i ≃+* S (indexEquiv R S φ i) :=
  factorEquivOfCoordinate R S φ (map_coordinate R S φ i)
end Factor
end ProfiniteDomain.LocalFactors
namespace ProfiniteDomain.Decomposition
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))
include hR hS hNR hNS
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
noncomputable def finiteTypeProfiniteEquiv (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact profiniteEquivCompletedStalks (Arithmetic.finite_closed_residue R)
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem exists_closedPointMatching (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact exists_closedPointMatching_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.PointBounds
open Module
theorem independent_restrictions {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) :
    LinearIndependent K (fun f : A →ₐ[B] K => fun i => f (t i)) := by
  classical
  let u : (A →ₐ[B] K) → (A →* K) := fun f => f.toRingHom.toMonoidHom
  have hu : Function.Injective u := fun f g e => AlgHom.ext fun a => DFunLike.congr_fun e a
  have chars : LinearIndependent K (fun f : A →ₐ[B] K => fun a => f a) :=
    (linearIndependent_monoidHom A K).comp u hu
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  apply (linearIndependent_iff'.mp chars) s c _ i hi
  let L : A →ₗ[B] K := ∑ f ∈ s, c f • f.toLinearMap
  have hspan : Submodule.span B (Set.range t) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (t j) = 0
    simpa [L, LinearMap.sum_apply, Finset.sum_apply] using congrFun h j
  funext a
  have ha : L a = 0 := hspan (by rw [ht]; trivial : a ∈ Submodule.span B (Set.range t))
  simpa [L, LinearMap.sum_apply, Finset.sum_apply] using ha
theorem pointFiber_card_le {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) : Nat.card (A →ₐ[B] K) ≤ m := by
  classical
  have h := independent_restrictions (K := K) t ht
  let : Finite (A →ₐ[B] K) := h.finite
  letI := Fintype.ofFinite (A →ₐ[B] K)
  simpa [Nat.card_eq_fintype_card] using h.fintype_card_le_finrank
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem finite_polynomial_map_bound {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  letI := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    letI : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
theorem finite_type_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (d m : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A), Function.Injective g ∧ g.Finite ∧
      ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  obtain ⟨d, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound d g hfinite
  exact ⟨d, m, g, hg, hfinite, hm⟩
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem intrinsic_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d m : ℕ, ringKrullDim A = d ∧ ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  obtain ⟨d, m, g, hinj, hfinite, bound⟩ := finite_type_point_bound k A
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hfinite
  refine ⟨d, m, (ringKrullDim_eq_of_injective_integral B A hinj).trans ?_, bound⟩
  change ringKrullDim (MvPolynomial (Fin d) k) = d
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
theorem finite_algHom_points [Algebra.FiniteType k A] [Finite K] : Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let values (f : A →ₐ[k] K) (i : s) := f i.1
  apply Finite.of_injective values
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun h ⟨x, hx⟩
noncomputable def principalClosedPoints (a : A) :
    ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a = 0} := by
  let I := Ideal.span ({a} : Set A)
  have kill (f : A →ₐ[k] K) (ha : f a = 0) : ∀ x ∈ I, f x = 0 := by
    have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
      intro x hx
      obtain rfl : x = a := hx
      exact ha
    exact fun x hx => hker hx
  let incl (f : (A ⧸ I) →ₐ[k] K) : {f : A →ₐ[k] K // f a = 0} :=
    ⟨f.comp (Ideal.Quotient.mkₐ k I), by
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a)), map_zero]⟩
  exact
    { toFun := incl
      invFun := fun f => Ideal.Quotient.liftₐ I f.1 (kill f.1 f.2)
      left_inv := fun f => Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
      right_inv := fun f => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _) }
noncomputable def principalOpenPoints (a : A) :
    (Localization.Away a →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a ≠ 0} := by
  let L := Localization.Away a
  let restrict (f : L →ₐ[k] K) : {f : A →ₐ[k] K // f a ≠ 0} :=
    ⟨f.comp (Algebra.algHom k A L), ((IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      f.toRingHom).ne_zero⟩
  let extend (f : {g : A →ₐ[k] K // g a ≠ 0}) : L →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr f.2)
  have hr (f : {g : A →ₐ[k] K // g a ≠ 0}) : (restrict (extend f)).1 = f.1 := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq a (g := f.1.toRingHom) (isUnit_iff_ne_zero.mpr f.2) x
  exact
    { toFun := restrict
      invFun := extend
      left_inv := fun f => IsLocalization.algHom_ext (Submonoid.powers a) (hr (restrict f))
      right_inv := fun f => Subtype.ext (hr f) }
noncomputable def principalPointPartition (a : A) :
    (((A ⧸ Ideal.span {a}) →ₐ[k] K) ⊕ (Localization.Away a →ₐ[k] K)) ≃ (A →ₐ[k] K) := by
  classical
  exact (Equiv.sumCongr (principalClosedPoints a) (principalOpenPoints a)).trans
    (Equiv.sumCompl (fun f : A →ₐ[k] K => f a = 0))
theorem point_count_open_add_closed (a : A) [Algebra.FiniteType k A] [Finite K] :
    Nat.card (A →ₐ[k] K) =
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) + Nat.card (Localization.Away a →ₐ[k] K) := by
  let : Finite (A →ₐ[k] K) := finite_algHom_points
  let : Finite ((A ⧸ Ideal.span {a}) →ₐ[k] K) :=
    Finite.of_injective (principalClosedPoints a) (principalClosedPoints a).injective
  let : Finite (Localization.Away a →ₐ[k] K) :=
    Finite.of_injective (principalOpenPoints a) (principalOpenPoints a).injective
  exact (Nat.card_congr (principalPointPartition a).symm).trans Nat.card_sum
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem principalBoundary_bound (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ∈ A⁰) (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞) + 1) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≤ C * Nat.card K ^ d := by
  let D := A ⧸ Ideal.span {a}
  rcases subsingleton_or_nontrivial D with htriv | hn
  · let : Subsingleton D := htriv
    refine ⟨0, ?_⟩
    intro K _ _ _
    let : IsEmpty (D →ₐ[k] K) := ⟨fun f => zero_ne_one
      (by simpa only [map_zero, map_one] using
        (congrArg f (Subsingleton.elim (0 : D) 1)) : (0 : K) = 1)⟩
    change Nat.card (D →ₐ[k] K) ≤ 0 * Nat.card K ^ d
    simp
  · let : Nontrivial D := hn
    obtain ⟨e, C, he, bound⟩ := intrinsic_point_bound k D
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha
    change ringKrullDim D + 1 ≤ ringKrullDim A at hdrop
    rw [he, hd] at hdrop
    have hnat : e + 1 ≤ d + 1 := by exact_mod_cast hdrop
    refine ⟨C, ?_⟩
    intro K _ _ _
    exact (bound K).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right Nat.card_pos (Nat.succ_le_succ_iff.mp hnat)))
private def pointsCongr {k A B K : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing K]
    [Algebra k A] [Algebra k B] [Algebra k K] (e : A ≃ₐ[k] B) :
    (A →ₐ[k] K) ≃ (B →ₐ[k] K) where
  toFun f := f.comp e.symm.toAlgHom
  invFun f := f.comp e.toAlgHom
  left_inv f := AlgHom.ext fun x => by simp
  right_inv f := AlgHom.ext fun x => by simp
theorem common_principal_open_point_bound (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ Nat.card (B →ₐ[k] K) + C * Nat.card K ^ d ∧
      Nat.card (B →ₐ[k] K) ≤ Nat.card (A →ₐ[k] K) + C * Nat.card K ^ d := by
  obtain ⟨c, hc⟩ := principalBoundary_bound k A a ha d da
  obtain ⟨c', hc'⟩ := principalBoundary_bound k B b hb d db
  refine ⟨max c c', ?_⟩
  intro K _ _ _
  have hopen := Nat.card_congr (pointsCongr (K := K) e)
  have hleft := point_count_open_add_closed (k := k) (K := K) a
  have hright := point_count_open_add_closed (k := k) (K := K) b
  have lc := (hc K).trans (Nat.mul_le_mul_right _ (le_max_left c c'))
  have rc := (hc' K).trans (Nat.mul_le_mul_right _ (le_max_right c c'))
  exact ⟨by omega, by omega⟩
end ProfiniteDomain.PointBounds
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem exists_away_isLocalization_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      IsLocalization.Away f (Localization.Away (algebraMap R T f)) := by
  classical
  have hRT : Function.Injective (algebraMap R T) := by
    intro a b hab
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R T K] using
      congrArg (algebraMap T K) hab
  have : IsDomain T := hTK.isDomain (algebraMap T K)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  obtain ⟨f, hf⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors R) s (algebraMap T K)
  have hf0 : (f : R) ≠ 0 := nonZeroDivisors.ne_zero f.property
  have hfT : algebraMap R T (f : R) ≠ 0 := by
    intro h
    exact hf0 (hRT (h.trans (map_zero _).symm))
  have hden : ∀ x ∈ Algebra.adjoin R (s : Set T),
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hf x hx
      refine ⟨1, a, ?_⟩
      apply hTK
      simpa only [pow_one, map_mul, ← IsScalarTower.algebraMap_apply R T K,
        Algebra.smul_def] using ha.symm
    | algebraMap a =>
      exact ⟨0, a, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * (f : R) ^ n + b * (f : R) ^ m, ?_⟩
      simp only [map_add, map_mul, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  have hall : ∀ x : T,
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a :=
    fun x => hden x (by rw [hs]; trivial)
  let U := Localization.Away (algebraMap R T (f : R))
  have hTU : Function.Injective (algebraMap T U) :=
    IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hfT)
  have hRU : Function.Injective (algebraMap R U) := by
    intro a b hab
    apply hRT
    apply hTU
    simpa only [← IsScalarTower.algebraMap_apply R T U] using hab
  refine ⟨f, hf0, ?_⟩
  apply IsLocalization.Away.mk
  · rw [IsScalarTower.algebraMap_apply R T U]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap R T (f : R))
  · intro z
    let x := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).1
    let n := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).2
    have hx : z * algebraMap T U (algebraMap R T (f : R)) ^ n = algebraMap T U x := by
      simpa only [map_pow] using
        IsLocalization.Away.sec_spec (S := U) (algebraMap R T (f : R)) z
    obtain ⟨m, a, ha⟩ := hall x
    refine ⟨n + m, a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R T U, pow_add, ← mul_assoc, hx]
    calc
      _ = algebraMap T U (algebraMap R T (f : R) ^ m * x) := by
        simp only [map_mul, map_pow, mul_comm]
      _ = algebraMap T U (algebraMap R T a) := congrArg (algebraMap T U) ha
      _ = algebraMap R U a := (IsScalarTower.algebraMap_apply R T U a).symm
  · intro a b hab
    exact ⟨0, by simpa using hRU hab⟩
theorem exists_away_equiv_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      Nonempty (Localization.Away f ≃ₐ[R] Localization.Away (algebraMap R T f)) := by
  obtain ⟨f, hf, hloc⟩ := exists_away_isLocalization_of_fraction_embedding R T K hTK
  letI := hloc
  exact ⟨f, hf, ⟨IsLocalization.algEquiv (Submonoid.powers f) _ _⟩⟩
end ProfiniteDomain.PointBounds
section PortModule13
section
universe u
open Polynomial
namespace Field
theorem exists_hypersurface_localization_embedding {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K} (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] :
    ∃ g : MvPolynomial (Fin (n + 1)) k, MvPolynomial.aeval t g ≠ 0 ∧
      IsDomain (Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) ∧
      ∃ (ι : Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g)) →ₐ[k] K)
        (j : B →ₐ[k] Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g))),
        Function.Injective ι ∧ ∀ b : B, ι (j b) = (b : K) := by
  classical
  let R0 := MvPolynomial (Fin (n + 1)) k
  let : Algebra R0 K := (MvPolynomial.aeval t).toAlgebra
  have hR0 : ∀ r : R0, algebraMap R0 K r = MvPolynomial.aeval t r := fun _ => rfl
  have hker' : ∀ f : R0[X], aeval y f = 0 ↔ P ∣ f := hker
  have hyint : IsIntegral R0 y := ⟨P, hP, (hker' P).mpr dvd_rfl⟩
  let S : Subalgebra R0 K := Algebra.adjoin R0 {y}
  have hSmem : ∀ z ∈ S, ∃ f : R0[X], z = aeval y f := fun z hz => by
    obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R0 y).le hz
    exact ⟨f, rfl⟩
  have hle : Algebra.adjoin k (Set.range t ∪ {y}) ≤ S.restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | rfl)
    · have : algebraMap R0 K (MvPolynomial.X i) = t i := by simp [hR0]
      rw [← this]
      exact S.algebraMap_mem _
    · exact Algebra.self_mem_adjoin_singleton R0 _
  have hden : ∀ z : K, ∃ g : R0, MvPolynomial.aeval t g ≠ 0 ∧ ∃ f : R0[X],
      MvPolynomial.aeval t g * z = aeval y f := by
    intro z
    have hz : z ∈ IntermediateField.adjoin k (Set.range t ∪ {y}) :=
      hgen ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    have hb' : b ∈ S := hle hb
    by_cases hb0 : b = 0
    · exact ⟨1, by simp, 0, by simp [hb0]⟩
    have hbS : (⟨b, hb'⟩ : S) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
    have hbint : IsIntegral R0 (⟨b, hb'⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).mp (adjoin_le_integralClosure hyint hb')
    have hcomap := Ideal.comap_ne_bot_of_integral_mem hbS (Ideal.mem_span_singleton_self _) hbint
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hr)
    have hcK : (c : K) * b = algebraMap R0 K r := congrArg Subtype.val hc
    obtain ⟨f, hf⟩ := hSmem _ (S.mul_mem c.2 (hle ha))
    refine ⟨r, fun h => hr0 (ht (by rw [h, map_zero])), f, ?_⟩
    rw [← hR0, ← hcK, ← hf]
    field_simp
  obtain ⟨SB, hSB⟩ := Algebra.FiniteType.out (R := k) (A := B)
  choose gs hgs fs hfs using fun b : B => hden b
  let g : R0 := ∏ b ∈ SB, gs b
  have hg : MvPolynomial.aeval t g ≠ 0 := by
    simp only [g, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hgs b
  have hKden : ∀ z ∈ Algebra.adjoin k (B.val '' (SB : Set B)),
      ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * z = aeval y f := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨1, C (∏ b' ∈ SB.erase b, gs b') * fs b, ?_⟩
      rw [pow_one, map_mul, aeval_C, ← hfs, hR0, ← mul_assoc, ← map_mul,
        Finset.prod_erase_mul _ _ hb]
      rfl
    | algebraMap c =>
      refine ⟨0, C (algebraMap k R0 c), ?_⟩
      rw [pow_zero, one_mul, aeval_C, hR0, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    | add z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', C (g ^ m') * f + C (g ^ m) * f', ?_⟩
      simp only [map_add, map_mul, aeval_C, hR0, map_pow, ← hf, ← hf']
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', f * f', ?_⟩
      rw [map_mul, ← hf, ← hf']
      ring
  have hBden : ∀ b : B, ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * b = aeval y f :=
    fun b => hKden b (by rw [← AlgHom.map_adjoin, hSB]; exact ⟨b, trivial, rfl⟩)
  let I : Ideal R0[X] := Ideal.span {P}
  let q : R0[X] →ₐ[k] K := (aeval y).restrictScalars k
  have hq : ∀ f, q f = 0 ↔ f ∈ I := fun f => (hker' f).trans Ideal.mem_span_singleton.symm
  let qbar : (R0[X] ⧸ I) →ₐ[k] K := Ideal.Quotient.liftₐ I q fun f hf => (hq f).mpr hf
  have hqbar : Function.Injective qbar := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hq f).mp ha)
  let γ : R0[X] ⧸ I := Ideal.Quotient.mk I (C g)
  have hqγ : qbar γ = MvPolynomial.aeval t g := by simp [qbar, γ, q, hR0]
  let T := Localization.Away γ
  let ι : T →ₐ[k] K := IsLocalization.Away.liftAlgHom γ (f := qbar)
    (by rw [hqγ]; exact isUnit_iff_ne_zero.mpr hg)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers γ) a
    have hx : qbar x = 0 := by
      have h := congrArg ι (IsLocalization.mk'_spec T x s)
      rw [map_mul, ha, zero_mul] at h
      simpa [ι] using h.symm
    show IsLocalization.mk' T x s = 0
    rw [hqbar (hx.trans (map_zero qbar).symm), IsLocalization.mk'_zero]
  have hB : B ≤ ι.range := by
    intro b hb
    obtain ⟨m, f, hf⟩ := hBden ⟨b, hb⟩
    refine ⟨IsLocalization.mk' T (Ideal.Quotient.mk I f) (⟨γ ^ m, m, rfl⟩ : Submonoid.powers γ), ?_⟩
    show ι _ = b
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift,
      IsLocalization.lift_mk'_spec]
    show q f = qbar (γ ^ m) * b
    rw [map_pow, hqγ]
    exact hf.symm
  let toT : B →ₐ[k] T :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (Subalgebra.inclusion hB)
  refine ⟨g, hg, Function.Injective.isDomain qbar hqbar, ι, toT, hι, ?_⟩
  intro b
  exact congrArg (fun z : ι.range => (z : K))
    ((AlgEquiv.ofInjective ι hι).apply_symm_apply (Subalgebra.inclusion hB b))
theorem exists_common_principal_open_of_hypersurface_model {k K : Type u}
    [Field k] [Field K] [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K}
    (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] [IsFractionRing B K] :
    let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
    IsDomain Q ∧ ∃ (a : B) (b : Q), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b) := by
  classical
  obtain ⟨g, hg, hQ, ι, j, hι, hcomm⟩ :=
    exists_hypersurface_localization_embedding ht hP hker hgen B
  let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
  let γ : Q := Ideal.Quotient.mk (Ideal.span {P}) (C g)
  let T := Localization.Away γ
  letI : IsDomain Q := hQ
  letI : Algebra B T := j.toRingHom.toAlgebra
  letI : Algebra T K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k B T :=
    IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  haveI : IsScalarTower B T K :=
    IsScalarTower.of_algebraMap_eq fun b => (hcomm b).symm
  haveI : Algebra.FiniteType k Q := inferInstance
  haveI : Algebra.FinitePresentation Q T := IsLocalization.Away.finitePresentation γ
  haveI : Algebra.FiniteType Q T :=
    Algebra.FiniteType.of_finitePresentation (R := Q) (A := T)
  haveI : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := Q) (A := T) inferInstance inferInstance
  haveI : Algebra.FiniteType B T :=
    Algebra.FiniteType.of_restrictScalars_finiteType k B T
  obtain ⟨a, ha, hU⟩ :=
    ProfiniteDomain.PointBounds.exists_away_isLocalization_of_fraction_embedding B T K hι
  let U := Localization.Away (algebraMap B T a)
  letI : IsLocalization.Away a U := hU
  haveI : IsDomain U := IsLocalization.Away.isDomain U ha
  haveI : Algebra.IsStandardOpenImmersion Q T := ⟨γ, inferInstance⟩
  haveI : Algebra.IsStandardOpenImmersion T U := inferInstance
  haveI : Algebra.IsStandardOpenImmersion Q U :=
    Algebra.IsStandardOpenImmersion.trans Q T U
  obtain ⟨b, hb⟩ := @Algebra.IsStandardOpenImmersion.exists_away Q U
    (inferInstance : CommSemiring Q) (inferInstance : CommSemiring U)
    (inferInstance : Algebra Q U) (inferInstance : Algebra.IsStandardOpenImmersion Q U)
  letI : IsLocalization.Away b U := hb
  have hb0 : b ≠ 0 := by
    intro h
    have hunit : IsUnit (algebraMap Q U b) :=
      IsLocalization.Away.algebraMap_isUnit b
    exact hunit.ne_zero (by simp [h])
  let eB : Localization.Away a ≃ₐ[B] U :=
    IsLocalization.algEquiv (Submonoid.powers a) _ _
  let eQ : Localization.Away b ≃ₐ[Q] U :=
    IsLocalization.algEquiv (Submonoid.powers b) _ _
  exact ⟨hQ, a, b, ha, hb0,
    ⟨(eB.restrictScalars k).trans (eQ.restrictScalars k).symm⟩⟩
end Field
end
end PortModule13
namespace ProfiniteDomain.Components
theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)
private theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))
private theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  rw [Polynomial.height_eq_height_add_one p P, h p hp]
theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ
theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))
theorem localDimension_eq_global_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : ringKrullDim (Localization.AtPrime m) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]
end ProfiniteDomain.Components
namespace ProfiniteDomain.PointBounds
theorem ringKrullDim_away_eq_of_affine_domain
    (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ringKrullDim (Localization.Away a) = ringKrullDim A := by
  let T := Localization.Away a
  letI : IsDomain T := IsLocalization.Away.isDomain T ha
  letI : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := T)
  letI : m.IsMaximal := hm
  letI : (m.under A).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint T a m).mp hm).1
  calc
    ringKrullDim T = ringKrullDim (Localization.AtPrime m) :=
      (Components.localDimension_eq_global_of_finiteType_field k T m).symm
    _ = (m.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height m _
    _ = ((m.under A).height : WithBot ℕ∞) :=
      congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞)) (IsLocalization.height_under (Submonoid.powers a) m).symm
    _ = ringKrullDim (Localization.AtPrime (m.under A)) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height _ _).symm
    _ = ringKrullDim A := Components.localDimension_eq_global_of_finiteType_field k A (m.under A)
theorem ringKrullDim_eq_of_common_principal_open
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ringKrullDim A = ringKrullDim B :=
  (ringKrullDim_away_eq_of_affine_domain k A a ha).symm.trans
    ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
      (ringKrullDim_away_eq_of_affine_domain k B b hb))
theorem ringKrullDim_monic_model (k : Type*) [Field k] (n : ℕ)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    [Nontrivial (AdjoinRoot P)] :
    ringKrullDim (AdjoinRoot P) = ((n : WithBot ℕ∞) + 1) := by
  let C := MvPolynomial (Fin (n + 1)) k
  let Q := AdjoinRoot P
  letI : Module.Finite C Q := hP.finite_adjoinRoot
  letI : Module.Free C Q := hP.free_adjoinRoot
  have h : ringKrullDim Q = ringKrullDim C :=
    ringKrullDim_eq_of_injective_integral C Q (FaithfulSMul.algebraMap_injective C Q)
  rw [h]
  change ringKrullDim (MvPolynomial (Fin (n + 1)) k) = _
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem normalized_count_difference_le {x y q C d : ℕ} (hq : 0 < q)
    (hxy : x ≤ y + C * q ^ d) (hyx : y ≤ x + C * q ^ d) :
    |(x : ℝ) / (q : ℝ) ^ (d + 1) - (y : ℝ) / (q : ℝ) ^ (d + 1)| ≤
      (C : ℝ) / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (x : ℝ) ≤ (y : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hxy
  have hy : (y : ℝ) ≤ (x : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hyx
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hq' _), div_le_div_iff₀ (pow_pos hq' _) hq']
  have hdiff : |(x : ℝ) - y| ≤ C * (q : ℝ) ^ d := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right hdiff hq'.le
theorem point_threshold_of_common_principal_open
    {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b)
    (L : (F : Type) → [Field F] → [Algebra k F] → ℝ)
    (hB : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F →
      |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - L F| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - L F| ≤ ε := by
  obtain ⟨C, hC⟩ := common_principal_open_point_bound k A B a b ha hb d da db e
  obtain ⟨M, hM⟩ := hB (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max M N, ?_⟩
  intro F _ _ _ hq
  have qpos : 0 < Nat.card F := Nat.card_pos
  have qpos' : (0 : ℝ) < Nat.card F := by exact_mod_cast qpos
  have large : (C : ℝ) / (ε / 2) ≤ Nat.card F :=
    hN.le.trans (by exact_mod_cast (le_max_right M N).trans hq)
  have small : (C : ℝ) / Nat.card F ≤ ε / 2 := by
    exact (div_le_iff₀ qpos').mpr (by simpa [mul_comm] using (div_le_iff₀ (half_pos hε)).mp large)
  have cmp := (normalized_count_difference_le qpos (hC F).1 (hC F).2).trans small
  have model := hM F ((le_max_left M N).trans hq)
  exact (abs_sub_le _ _ _).trans ((add_le_add cmp model).trans (by linarith))
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open Polynomial
open scoped nonZeroDivisors
theorem affine_point_threshold_of_monic_model
    (k K : Type) [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {d : ℕ} (t : Fin (d + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (d + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (hpoints : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F],
      M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε) :
    ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  let Q := Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}
  obtain ⟨hQ, a, b, ha, hb, ⟨e⟩⟩ :=
    Field.exists_common_principal_open_of_hypersurface_model ht hP hker hgen A
  letI : IsDomain Q := hQ
  letI : Nontrivial (AdjoinRoot P) := (inferInstance : Nontrivial Q)
  have hdimQ : ringKrullDim Q = (d : WithBot ℕ∞) + 1 := ringKrullDim_monic_model k d P hP
  have hdimA := (ringKrullDim_eq_of_common_principal_open k A Q a b ha hb e).trans hdimQ
  refine ⟨hdimA, fun ε hε => ?_⟩
  apply point_threshold_of_common_principal_open a b (mem_nonZeroDivisors_of_ne_zero ha)
    (mem_nonZeroDivisors_of_ne_zero hb) d hdimA hdimQ e (fun _ _ _ => 1) _ hε
  intro δ hδ
  obtain ⟨M, hM⟩ := hpoints δ hδ
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  letI := Fintype.ofFinite F
  exact hM F hF
end ProfiniteDomain.PointBounds

end
section
namespace ProfiniteDomain.PointBounds
open Polynomial ProfiniteDomain.GenericLine
universe u
noncomputable section
theorem exists_monic_quotient_point_threshold_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨E, _, _, p, hind, hgenerate, hirr⟩ :=
    exists_generic_plane_of_primitive_model t ht y P hP hker hder hgen
  exact exists_monic_quotient_point_threshold_of_generic_plane P hP p hind hgenerate hirr hε
theorem exists_primitive_model_with_point_threshold
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F],
        M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen⟩ :=
    Field.exists_primitive_hypersurface_model k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen, fun _ hε =>
    exists_monic_quotient_point_threshold_of_primitive_model t ht y P hP hker hder hgen hε⟩
end
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open Polynomial
open scoped nonZeroDivisors
theorem exists_affine_point_threshold_of_transcendental
    (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {z : K} (hz : Transcendental k z) :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  obtain ⟨d, t, y, P, ht, hP, hker, _hder, hgen, hpoints⟩ :=
    exists_primitive_model_with_point_threshold k K hz
  exact ⟨d, affine_point_threshold_of_monic_model k K A t ht y P hP hker hgen hpoints⟩
end ProfiniteDomain.PointBounds

end
section
open scoped TensorProduct
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors
theorem algebraicClosure_eq_separableClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    algebraicClosure k K = separableClosure k K := by
  ext x
  simp only [mem_algebraicClosure_iff', mem_separableClosure_iff]
  exact ⟨fun hx => PerfectField.separable_of_irreducible (minpoly.irreducible hx),
    IsSeparable.isIntegral⟩
theorem moduleFinite_algebraicClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Module.Finite k (algebraicClosure k K) := by
  rw [algebraicClosure_eq_separableClosure]
  exact part2 k K (IntermediateField.fg_top k K)
theorem finite_algebraicClosure
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Finite (algebraicClosure k K) := by
  classical
  letI := moduleFinite_algebraicClosure k K
  let b := Module.finBasis k (algebraicClosure k K)
  exact Finite.of_injective b.equivFun b.equivFun.injective
theorem separableClosure_over_constants_eq_bot
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    separableClosure (algebraicClosure k K) K = ⊥ := by
  apply bot_unique
  intro x hx
  rw [← algebraicClosure.algebraicClosure_eq_bot k K]
  exact (mem_separableClosure_iff.mp hx).isIntegral
theorem fractionRing_constants_finite
    (k A K : Type*) [Field k] [Finite k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    Module.Finite k (algebraicClosure k K) ∧ Finite (algebraicClosure k K) := by
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  exact ⟨moduleFinite_algebraicClosure k K, finite_algebraicClosure k K⟩
end ProfiniteDomain.FiniteConstants
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors TensorProduct
theorem isDomain_tensor_algebraicClosure_over_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    IsDomain (K ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  letI : PerfectField E := Algebra.IsAlgebraic.perfectField k
  letI : IsSepClosure E (AlgebraicClosure E) :=
    ⟨IsSepClosed.of_isAlgClosed (AlgebraicClosure E), inferInstance⟩
  have hsc : separableClosure E K = ⊥ := separableClosure_over_constants_eq_bot k K
  letI : IsDomain (K ⊗[E] SeparableClosure E) :=
    geomIrred_tensor_sep_isDomain E K hsc
  let e : AlgebraicClosure E ≃ₐ[E] SeparableClosure E :=
    IsSepClosure.equiv E (AlgebraicClosure E) (SeparableClosure E)
  let t : (K ⊗[E] AlgebraicClosure E) ≃ₐ[E] (K ⊗[E] SeparableClosure E) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) e
  exact t.toMulEquiv.isDomain (K ⊗[E] SeparableClosure E)
theorem isDomain_tensor_algebraicClosure_of_injective_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra (algebraicClosure k K) A]
    (ι : A →ₐ[algebraicClosure k K] K) (hι : Function.Injective ι) :
    IsDomain (A ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) :=
    isDomain_tensor_algebraicClosure_over_constants k K
  let eK : (Ω ⊗[E] K) ≃ₐ[E] (K ⊗[E] Ω) := Algebra.TensorProduct.comm E Ω K
  letI : IsDomain (Ω ⊗[E] K) := eK.toMulEquiv.isDomain (K ⊗[E] Ω)
  let φ : (Ω ⊗[E] A) →ₐ[Ω] (Ω ⊗[E] K) :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) ι
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (R := E) (M := Ω) ι.toLinearMap hι
  letI : IsDomain (Ω ⊗[E] A) := Function.Injective.isDomain φ.toRingHom hφ
  exact (Algebra.TensorProduct.comm E A Ω).toMulEquiv.isDomain (Ω ⊗[E] A)
end ProfiniteDomain.FiniteConstants
namespace ProfiniteDomain.Spreading
open scoped nonZeroDivisors
section CanonicalMap
variable (A K : Type*) [CommRing A] [IsDomain A] [Field K]
variable [Algebra A K] [IsFractionRing A K]
noncomputable def awayToFraction (f : A) (hf : f ≠ 0) :
    Localization.Away f →ₐ[A] K :=
  Localization.mapToFractionRing K (Submonoid.powers f) (Localization.Away f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
@[simp]
theorem awayToFraction_algebraMap (f : A) (hf : f ≠ 0) (a : A) :
    awayToFraction A K f hf (algebraMap A (Localization.Away f) a) =
      algebraMap A K a :=
  (awayToFraction A K f hf).commutes a
theorem awayToFraction_injective (f : A) (hf : f ≠ 0) :
    Function.Injective (awayToFraction A K f hf) := by
  let L := Localization.Away f
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers f) (awayToFraction A K f hf).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    awayToFraction A K f hf (algebraMap A L x) =
      awayToFraction A K f hf (algebraMap A L y)
  rw [awayToFraction_algebraMap, awayToFraction_algebraMap]
  exact hL.eq_iff.trans (IsFractionRing.injective A K).eq_iff.symm
end CanonicalMap
section FiniteTypeLift
variable (k A C K : Type*) [CommRing k] [CommRing A] [IsDomain A]
variable [CommRing C] [Field K] [Algebra k A] [Algebra k C] [Algebra k K]
variable [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
variable [Algebra.FiniteType k C]
theorem exists_away_lift_of_finiteType (φ : C →ₐ[k] K) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := C)
  let T : Subalgebra A K := Algebra.adjoin A (φ '' (s : Set C))
  let : Algebra.FiniteType A T :=
    Algebra.FiniteType.adjoin_of_finite (s.finite_toSet.image φ)
  have htop : (⊤ : Subalgebra k C) ≤ (T.restrictScalars k).comap φ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro c hc
    change φ c ∈ T
    exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
  let i : C →ₐ[k] T := φ.codRestrict (T.restrictScalars k)
    (fun c => htop (show c ∈ (⊤ : Subalgebra k C) from trivial))
  have hTK : Function.Injective (algebraMap T K) := Subtype.val_injective
  obtain ⟨f, hf, ⟨e⟩⟩ :=
    PointBounds.exists_away_equiv_of_fraction_embedding A T K hTK
  let U := Localization.Away (algebraMap A T f)
  have hu : IsUnit (T.val (algebraMap A T f)) := by
    change IsUnit (algebraMap A K f)
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hf
    apply IsFractionRing.injective A K
    simpa only [map_zero] using h
  let uK : U →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom (A := A) (R := T) (S := U) (P := K)
      (f := T.val) (algebraMap A T f) hu
  have huK (t : T) : uK (algebraMap T U t) = (t : K) :=
    IsLocalization.Away.lift_eq (S := U) (g := T.val.toRingHom)
      (algebraMap A T f) hu t
  have he : uK.comp e.toAlgHom = awayToFraction A K f hf :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers f)).elim _ _
  let g : C →ₐ[k] Localization.Away f :=
    (e.symm.toAlgHom.restrictScalars k).comp ((IsScalarTower.toAlgHom k T U).comp i)
  refine ⟨f, hf, g, ?_⟩
  apply AlgHom.ext
  intro c
  change awayToFraction A K f hf (e.symm (algebraMap T U (i c))) = φ c
  rw [← he]
  change uK (e (e.symm (algebraMap T U (i c)))) = φ c
  rw [e.apply_symm_apply]
  exact huK (i c)
theorem exists_away_lift_of_finiteType_injective (φ : C →ₐ[k] K)
    (hφ : Function.Injective φ) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      Function.Injective g ∧ ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  obtain ⟨f, hf, g, hg⟩ := exists_away_lift_of_finiteType k A C K φ
  refine ⟨f, hf, g, ?_, hg⟩
  intro c d h
  apply hφ
  rw [← DFunLike.congr_fun hg c, ← DFunLike.congr_fun hg d]
  exact congrArg (awayToFraction A K f hf) h
end FiniteTypeLift
end ProfiniteDomain.Spreading
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors TensorProduct
theorem exists_away_over_constants
    (k A K : Type*) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : algebraicClosure k K →ₐ[k] Localization.Away f,
      Function.Injective g ∧
      ((Spreading.awayToFraction A K f hf).restrictScalars k).comp g =
        (algebraicClosure k K).val ∧
      (letI : Algebra (algebraicClosure k K) (Localization.Away f) :=
        g.toRingHom.toAlgebra
       IsScalarTower k (algebraicClosure k K) (Localization.Away f) ∧
       Algebra.FiniteType (algebraicClosure k K) (Localization.Away f) ∧
       IsDomain ((Localization.Away f) ⊗[algebraicClosure k K]
         AlgebraicClosure (algebraicClosure k K))) := by
  let E := algebraicClosure k K
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  letI : Module.Finite k E := moduleFinite_algebraicClosure k K
  obtain ⟨f, hf, g, hginj, hg⟩ :=
    Spreading.exists_away_lift_of_finiteType_injective k A E K
      E.val E.val.injective
  refine ⟨f, hf, g, hginj, hg, ?_⟩
  let L := Localization.Away f
  letI : Algebra E L := g.toRingHom.toAlgebra
  letI : IsScalarTower k E L := IsScalarTower.of_algHom g
  letI : Algebra.FinitePresentation A L := IsLocalization.Away.finitePresentation f
  letI : Algebra.FiniteType k L :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A)
      (inferInstance : Algebra.FiniteType A L)
  have hft : Algebra.FiniteType E L :=
    Algebra.FiniteType.of_restrictScalars_finiteType k E L
  let ι : L →ₐ[E] K :=
    { (Spreading.awayToFraction A K f hf).toRingHom with
      commutes' := fun x => DFunLike.congr_fun hg x }
  have hι : Function.Injective ι := Spreading.awayToFraction_injective A K f hf
  exact ⟨inferInstance, hft,
    isDomain_tensor_algebraicClosure_of_injective_constants k K L ι hι⟩
end ProfiniteDomain.FiniteConstants
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace ProfiniteDomain.ClosedPointDegree
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p
end ProfiniteDomain.ClosedPointDegree
namespace ProfiniteDomain.ConstantFieldPoints
section Restriction
variable {k E A F : Type*} [CommRing k] [CommRing E] [CommRing A] [CommRing F]
    [Algebra k E] [Algebra k A] [Algebra k F]
abbrev constantPointFiber (ι : E →ₐ[k] A) (η : E →ₐ[k] F) :=
  {f : A →ₐ[k] F // f.comp ι = η}
def pointRestrictionEquiv (ι : E →ₐ[k] A) :
    (A →ₐ[k] F) ≃ Σ η : E →ₐ[k] F, constantPointFiber ι η :=
  (Equiv.sigmaFiberEquiv fun f : A →ₐ[k] F => f.comp ι).symm
theorem natCard_points_eq_sum_fibers (ι : E →ₐ[k] A)
    [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)] :
    Nat.card (A →ₐ[k] F) =
      ∑ η : E →ₐ[k] F, Nat.card (constantPointFiber ι η) := by
  classical
  rw [Nat.card_congr (pointRestrictionEquiv ι), Nat.card_sigma]
def constantPointFiberEquiv
    [Algebra E A] [Algebra E F] [IsScalarTower k E A] [IsScalarTower k E F] :
    constantPointFiber (IsScalarTower.toAlgHom k E A) (IsScalarTower.toAlgHom k E F) ≃
      (A →ₐ[E] F) where
  toFun f :=
    { f.1.toRingHom with
      commutes' := fun x => DFunLike.congr_fun f.2 x }
  invFun g := ⟨g.restrictScalars k, by ext x; exact g.commutes x⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv g := by
    ext x
    rfl
theorem relative_error_le_embedding_count
    (ι : E →ₐ[k] A) [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)]
    (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q - Nat.card (E →ₐ[k] F)| ≤
      Nat.card (E →ₐ[k] F) * ε := by
  classical
  have hcard : (Nat.card (A →ₐ[k] F) : ℝ) =
      ∑ η : E →ₐ[k] F, (Nat.card (constantPointFiber ι η) : ℝ) := by
    exact_mod_cast natCard_points_eq_sum_fibers (F := F) ι
  calc
    _ = |∑ η : E →ₐ[k] F, ((Nat.card (constantPointFiber ι η) : ℝ) / Q - 1)| := by
      rw [hcard]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
    _ ≤ ∑ η : E →ₐ[k] F, |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _η : E →ₐ[k] F, ε := Finset.sum_le_sum fun η _ => hfiber η
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]
end Restriction
theorem natCard_constantEmbeddings
    (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Finite F] :
    Nat.card (E →ₐ[k] F) =
      if Module.finrank k E ∣ Module.finrank k F then Module.finrank k E else 0 := by
  classical
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · let : IsEmpty (E →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty
theorem relative_error_periodic_of_fiber_bounds
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F]
    [Finite E] [Finite F] [Algebra.FiniteType k A]
    (ι : E →ₐ[k] A) (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q -
        (if Module.finrank k E ∣ Module.finrank k F
         then (Module.finrank k E : ℝ) else 0)| ≤
      (if Module.finrank k E ∣ Module.finrank k F
       then (Module.finrank k E : ℝ) else 0) * ε := by
  classical
  let : Finite (A →ₐ[k] F) := ProfiniteDomain.ClosedPointDegree.finite_algHom k A F
  have h := relative_error_le_embedding_count ι Q ε hfiber
  rw [natCard_constantEmbeddings k E F] at h
  split_ifs at h ⊢ <;> simpa using h
end ProfiniteDomain.ConstantFieldPoints
namespace ProfiniteDomain.ConstantFieldPoints
theorem periodic_threshold_of_constant_field
    (k E A : Type) [Field k] [Field E] [CommRing A] [Finite k] [Finite E]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [Algebra.FiniteType k A] (d : ℕ)
    (hgeom : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
        (if Module.finrank k E ∣ Module.finrank k F then (Module.finrank k E : ℝ) else 0)| ≤ ε := by
  classical
  let r : ℝ := Module.finrank k E
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Module.finrank_pos (R := k) (M := E))
  let δ := ε / r
  have hδ : 0 < δ := div_pos hε hr
  obtain ⟨M, hM⟩ := hgeom δ hδ
  refine ⟨M, ?_⟩
  intro F _ _ _ hF
  let ι := IsScalarTower.toAlgHom k E A
  have fibers (η : E →ₐ[k] F) :
      |(Nat.card (constantPointFiber ι η) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ δ := by
    letI : Algebra E F := η.toRingHom.toAlgebra
    letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
    have heq : IsScalarTower.toAlgHom k E F = η := AlgHom.ext fun _ => rfl
    have hc := Nat.card_congr (constantPointFiberEquiv (k := k) (E := E) (A := A) (F := F))
    rw [heq] at hc
    simpa only [ι, hc] using hM F hF
  apply (relative_error_periodic_of_fiber_bounds ι ((Nat.card F : ℝ)^d) δ fibers).trans
  split_ifs
  · change r * (ε / r) ≤ ε
    exact le_of_eq (by field_simp)
  · simpa using hε.le
end ProfiniteDomain.ConstantFieldPoints
open scoped TensorProduct
namespace ProfiniteDomain.PointBounds
theorem natCard_points_of_domain_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : Ring.KrullDimLE 0 A) [Field F] [Finite F]
    [Algebra k F] : Nat.card (A →ₐ[k] F) =
      if Module.finrank k A ∣ Module.finrank k F then Module.finrank k A else 0 := by
  classical
  letI : Ring.KrullDimLE 0 A := hdim
  letI : Field A := (Ring.KrullDimLE.isField_of_isDomain (R := A)).toField
  by_cases h : Module.finrank k A ∣ Module.finrank k F
  · rw [if_pos h]
    exact FiniteField.natCard_algHom_of_finrank_dvd h
  · rw [if_neg h]
    letI : IsEmpty (A →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct nonZeroDivisors
theorem integral_periodic_threshold_of_geometric
    (k A : Type) [Field k] [Finite k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A = d)
    (geom : ∀ (E B : Type) [Field E] [Finite E] [CommRing B] [Algebra E B]
      [Algebra.FiniteType E B] [IsDomain (B ⊗[E] AlgebraicClosure E)] (n : ℕ),
      ringKrullDim B = (n : WithBot ℕ∞) + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
        M ≤ Nat.card F → |(Nat.card (B →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (if r ∣ Module.finrank k F then (r : ℝ) else 0)| ≤ ε := by
  classical
  cases d with
  | zero =>
    have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr hd.le
    letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hle
    refine ⟨Module.finrank k A, Module.finrank_pos, fun ε hε => ⟨0, ?_⟩⟩
    intro F _ _ _ _
    rw [natCard_points_of_domain_dim_zero k A F hle]
    split_ifs <;> simpa using hε.le
  | succ n =>
    let K := FractionRing A
    let E := algebraicClosure k K
    letI : Finite E := (FiniteConstants.fractionRing_constants_finite k A K).2
    obtain ⟨f, hf, g, _, _, hL⟩ := FiniteConstants.exists_away_over_constants k A K
    let L := Localization.Away f
    letI : Algebra E L := g.toRingHom.toAlgebra
    obtain ⟨htower, hft, hdom⟩ := hL
    letI : IsScalarTower k E L := htower
    letI : Algebra.FiniteType E L := hft
    letI : IsDomain (L ⊗[E] AlgebraicClosure E) := hdom
    letI : Algebra.FiniteType k L :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := L) inferInstance inferInstance
    have da : ringKrullDim A = (n : WithBot ℕ∞) + 1 := by simpa using hd
    have dl : ringKrullDim L = (n : WithBot ℕ∞) + 1 :=
      (ringKrullDim_away_eq_of_affine_domain k A f hf).trans da
    let common := (IsLocalization.atOne L (Localization.Away (1 : L))).restrictScalars k
    let r := Module.finrank k E
    refine ⟨r, Module.finrank_pos, fun ε hε => ?_⟩
    apply point_threshold_of_common_principal_open f (1 : L)
      (mem_nonZeroDivisors_of_ne_zero hf) (one_mem _) n da dl common
      (fun F _ _ => if r ∣ Module.finrank k F then (r : ℝ) else 0) _ hε
    intro δ hδ
    exact ConstantFieldPoints.periodic_threshold_of_constant_field k E L (n+1)
      (geom E L n dl) hδ
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct nonZeroDivisors
theorem fraction_tensor_domain (k B Ω : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Field Ω] [Algebra k Ω] [IsDomain (B ⊗[k] Ω)] :
    IsDomain ((FractionRing B) ⊗[k] Ω) := by
  let T := B ⊗[k] Ω
  let K := FractionRing B
  have hinj : Function.Injective (algebraMap B T) :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k Ω).injective
  have hsub : Algebra.algebraMapSubmonoid T (nonZeroDivisors B) ≤ nonZeroDivisors T := by
    rintro x ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero _).symm)))
  letI : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors B)) (T ⊗[B] K) :=
    IsLocalization.tensor K (nonZeroDivisors B)
  letI : IsDomain (T ⊗[B] K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hsub
  let e : T ⊗[B] K ≃ₐ[B] K ⊗[k] Ω := (Algebra.TensorProduct.comm B T K).trans
    ((Algebra.TensorProduct.cancelBaseChange k B K K Ω).restrictScalars B)
  exact e.toMulEquiv.isDomain_iff.mp inferInstance
theorem exists_transcendental_fraction_of_positive_dim
    (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (d : ℕ) (hd : ringKrullDim B = (d : WithBot ℕ∞) + 1) :
    ∃ z : FractionRing B, Transcendental k z := by
  classical
  let K := FractionRing B
  by_contra h
  have ha (z : K) : IsAlgebraic k z := by
    by_contra hn
    exact h ⟨z, hn⟩
  let f := IsScalarTower.toAlgHom k B K
  letI : Algebra.IsIntegral k B := ⟨fun b =>
    (isIntegral_algHom_iff f (IsFractionRing.injective B K)).mp (ha (f b)).isIntegral⟩
  letI : Module.Finite k B := Algebra.IsIntegral.finite
  have hle := Ring.krullDimLE_iff.mp ((Module.finite_iff_krullDimLE_zero k B).mp inferInstance)
  rw [hd] at hle
  have impossible : d+1 ≤ 0 := by exact_mod_cast hle
  omega
theorem geometric_point_threshold_of_generic_models
    (k B : Type) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ) (hd : ringKrullDim B = (n : WithBot ℕ∞)+1)
    (model : ∀ (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
      [IsDomain (K ⊗[k] AlgebraicClosure k)]
      (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
      (z : K), Transcendental k z → ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞)+1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(d+1) - 1| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε := by
  classical
  let φ : B →ₐ[k] B ⊗[k] AlgebraicClosure k := Algebra.TensorProduct.includeLeft
  letI : IsDomain B := Function.Injective.isDomain φ.toRingHom
    (Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k (AlgebraicClosure k)).injective)
  let K := FractionRing B
  let f := IsScalarTower.toAlgHom k B K
  let A := f.range
  let e : B ≃ₐ[k] A := AlgEquiv.ofInjective f (IsFractionRing.injective B K)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  letI : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective B z
    exact ⟨e x, e y, h.symm⟩
  letI : Algebra.EssFiniteType B K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors B)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k B K
  letI : IsDomain (K ⊗[k] AlgebraicClosure k) := fraction_tensor_domain k B (AlgebraicClosure k)
  obtain ⟨z, hz⟩ := exists_transcendental_fraction_of_positive_dim k B n hd
  obtain ⟨d, hdim, hpoints⟩ := model K A z hz
  have hdim' := hd.symm.trans ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans hdim)
  have hnat : n + 1 = d + 1 := by exact_mod_cast hdim'
  intro ε hε
  obtain ⟨M,hM⟩ := hpoints ε hε
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  rw [Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl (R := k) (A₁ := F))), hnat]
  exact hM F hF
end ProfiniteDomain.PointBounds

end
section
namespace ProfiniteDomain.Components
variable {A : Type*} [CommRing A]
private theorem exists_separator (P : Ideal A) (hp : P.IsPrime)
    (T : Finset (Ideal A)) (hT : ∀ Q ∈ T, ¬ Q ≤ P) :
    ∃ a : A, a ∉ P ∧ ∀ Q ∈ T, a ∈ Q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | @insert Q T hQT ih =>
    have hQP := hT Q (Finset.mem_insert_self Q T)
    have hex : ∃ x : A, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact hQP (fun x hx => h x hx)
    obtain ⟨x, hxQ, hxP⟩ := hex
    obtain ⟨y, hyP, hy⟩ := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
    refine ⟨x * y, fun h => (hp.mem_or_mem h).elim hxP hyP, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · exact J.mul_mem_right y hxQ
    · exact J.mul_mem_left x (hy J hJ)
theorem exists_closedPoint_on_only_component [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ m : MaximalSpectrum A, P.1 ≤ m.1 ∧ f ∉ m.1 ∧
      ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P := by
  classical
  have hp : P.1.IsPrime := P.property.1.1
  let others := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase P.1
  have hothers : ∀ Q ∈ others, ¬ Q ≤ P.1 := by
    intro Q hQ hle
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have hmin : Q ∈ minimalPrimes A := by simpa using hmem
    exact hne (le_antisymm hle (P.property.2 ⟨hmin.1.1, bot_le⟩ hle))
  obtain ⟨a, haP, ha⟩ := exists_separator P.1 hp others hothers
  have haf : a * f ∉ P.1 := fun h => (hp.mem_or_mem h).elim haP hf
  obtain ⟨M, hPM, hM, hafM⟩ : ∃ M : Ideal A, P.1 ≤ M ∧ M.IsMaximal ∧ a * f ∉ M := by
    by_contra! h
    apply haf
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing A) P.1 hp]
    exact Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
  refine ⟨⟨M, hM⟩, hPM, fun h => hafM (M.mul_mem_left a h), ?_⟩
  intro Q hQM
  apply Subtype.ext
  by_contra hne
  have hmem : Q.1 ∈ others := by
    apply Finset.mem_erase.mpr
    exact ⟨hne, by simp⟩
  exact hafM (M.mul_mem_right f (hQM (ha Q.1 hmem)))
theorem le_every_prime_below_private_closedPoint
    (P : minimalPrimes A) (m : MaximalSpectrum A)
    (hprivate : ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P)
    (J : Ideal A) (hJ : J.IsPrime) (hJm : J ≤ m.1) : P.1 ≤ J := by
  let : J.IsPrime := hJ
  obtain ⟨Q, hQ, hQJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  have heq := hprivate ⟨Q, hQ⟩ (hQJ.trans hJm)
  exact (congrArg Subtype.val heq) ▸ hQJ
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
variable {A : Type*} [CommRing A]
def quotientPoint (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨q.asIdeal.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩
set_option maxHeartbeats 1200000 in
def quotientPrimeInterval (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    Set.Iic m ≃o Set.Iic (quotientPoint I m (h m le_rfl)) where
  toFun q := ⟨quotientPoint I q.1 (h q.1 q.2), Ideal.map_mono q.2⟩
  invFun q := by
    let mk := Ideal.Quotient.mk I
    refine ⟨⟨q.1.asIdeal.comap mk, Ideal.comap_isPrime mk q.1.asIdeal⟩, ?_⟩
    have hle : q.1.asIdeal.comap mk ≤ (m.asIdeal.map mk).comap mk :=
      Ideal.comap_mono q.2
    exact hle.trans_eq (Ideal.comap_map_mk (h m le_rfl))
  left_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.comap_map_mk (h q.1 q.2)
  right_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.1.asIdeal
  map_rel_iff' := by
    intro q r
    change q.1.asIdeal.map (Ideal.Quotient.mk I) ≤ r.1.asIdeal.map (Ideal.Quotient.mk I) ↔
      q.1.asIdeal ≤ r.1.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_mk (h r.1 r.2)]
theorem localDimension_eq_quotient (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) =
      ringKrullDim (Localization.AtPrime (quotientPoint I m (h m le_rfl)).asIdeal) := by
  let q := quotientPoint I m (h m le_rfl)
  let ambient := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime m.asIdeal) m.asIdeal
  let component := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime q.asIdeal) q.asIdeal
  exact Order.krullDim_eq_of_orderIso ((ambient.trans (quotientPrimeInterval I m h)).trans component.symm)
theorem exists_closedPoint_with_component_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ (m : MaximalSpectrum A) (hPm : P.1 ≤ m.asIdeal), f ∉ m.asIdeal ∧
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) =
        ringKrullDim (Localization.AtPrime (quotientPoint P.1 m.toPrimeSpectrum hPm).asIdeal) := by
  obtain ⟨m, hPm, hfm, hprivate⟩ := exists_closedPoint_on_only_component P f hf
  refine ⟨m, hPm, hfm, localDimension_eq_quotient P.1 m.toPrimeSpectrum ?_⟩
  intro q hqm
  exact le_every_prime_below_private_closedPoint P m hprivate q.asIdeal q.isPrime hqm
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
open IsLocalRing
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)
theorem parameterCover_iff_height_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) : ParameterCover A n ↔ (maximalIdeal A).height ≤ n := by
  constructor
  · rintro ⟨s, hcard, hproper, k, hpower⟩
    have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      refine ⟨⟨inferInstance, hproper⟩, ?_⟩
      intro J hJ _
      let : J.IsPrime := hJ.1
      exact Ideal.IsPrime.le_of_pow_le (hpower.trans hJ.2)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans (by exact_mod_cast hcard)
  · intro h
    obtain ⟨s, hmin, hcard⟩ :=
      (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hrad : maximalIdeal A ≤ (Ideal.span (s : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      exact hmin.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨s, ?_, hmin.le, k, hk⟩
    exact_mod_cast hcard.trans_le h
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, k, ?_⟩
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk
theorem ParameterCover.descend {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B)
    (truncation : ∀ k : ℕ, ∃ g : B →+* A ⧸ maximalIdeal A ^ k,
      g.comp f = Ideal.Quotient.mk (maximalIdeal A ^ k)) {n : ℕ} (h : ParameterCover B n) :
    ParameterCover A n := by
  classical
  obtain ⟨s, hcard, hproper, k, hpow⟩ := h
  let m := maximalIdeal A
  let mk := Ideal.Quotient.mk (m ^ (k + 1))
  obtain ⟨g, hg⟩ := truncation (k + 1)
  choose lift hlift using fun b : B => (Ideal.Quotient.mk_surjective (I := m ^ (k+1)) (g b))
  let t := s.image lift
  let I := Ideal.span (t : Set A)
  have hI : I.map mk = (Ideal.span (s : Set B)).map g := by
    change (Ideal.span ((s.image lift : Finset A) : Set A)).map mk = _
    rw [Ideal.map_span, Ideal.map_span, Finset.coe_image, Set.image_image]
    exact congrArg (fun v : B → A ⧸ m ^ (k + 1) => Ideal.span (v '' (s : Set B))) (funext hlift)
  have hm' : (maximalIdeal B).map g = m.map mk := by rw [← hm, Ideal.map_map, hg]
  have hIm : I ≤ m := by
    have himage : I.map mk ≤ m.map mk := by rw [hI, ← hm']; exact Ideal.map_mono hproper
    have hle := Ideal.map_le_iff_le_comap.mp himage
    exact hle.trans_eq (Ideal.comap_map_mk (Ideal.pow_le_self (Nat.succ_ne_zero k)))
  have hpow' : (m ^ k).map mk ≤ I.map mk := by
    rw [Ideal.map_pow, ← hm', hI, ← Ideal.map_pow]
    exact Ideal.map_mono hpow
  have hlifted : m ^ k ≤ I ⊔ m ^ (k+1) := by
    have hh := Ideal.map_le_iff_le_comap.mp hpow'
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective I] at hh
    simpa only [mk, Ideal.mk_ker] using hh
  have hfinal : m ^ k ≤ I :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (m ^ k))
      (maximalIdeal_le_jacobson (⊥ : Ideal A)) (by simpa only [m, Ideal.smul_eq_mul, pow_succ'] using hlifted)
  exact ⟨t, Finset.card_image_le.trans hcard, hIm, k, hfinal⟩
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
open IsLocalRing
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm
private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]
end ProfiniteDomain.Components
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem exists_matching_localDimensions (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S,
      ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ r).1
  exact Components.localDimension_eq_of_completionEquiv (Stalk r) (Stalk (σ r)) g
private theorem globalDimension_le_of_matching {A B : Type} [CommRing A] [CommRing B]
    (σ : MaximalSpectrum A → MaximalSpectrum B)
    (h : ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r))) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let r : MaximalSpectrum A := ⟨M, hm⟩
  let : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk r) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk r)).symm
    _ = ringKrullDim (Stalk (σ r)) := h r
    _ = (σ r).asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top (σ r).isMaximal.ne_top
theorem globalDimension_eq_of_profiniteEquiv (e : profCompl R ≃+* profCompl S) :
    ringKrullDim R = ringKrullDim S := by
  obtain ⟨σ, h⟩ := exists_matching_localDimensions e
  refine le_antisymm (globalDimension_le_of_matching σ h) (globalDimension_le_of_matching σ.symm ?_)
  intro s
  obtain ⟨r, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply]
  exact (h r).symm
theorem componentDimension_eq_of_sourceClosedDimensions (e : profCompl R ≃+* profCompl S)
    (hd : ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim R)
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans_eq (globalDimension_eq_of_profiniteEquiv e).symm) ?_
  have h1 : (1 : S) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  obtain ⟨σ, hσ⟩ := exists_matching_localDimensions e
  obtain ⟨r, rfl⟩ := σ.surjective s
  let q := Components.quotientPoint P.1 (σ r).toPrimeSpectrum hPs
  calc
    ringKrullDim R = ringKrullDim (Stalk r) := (hd r).symm
    _ = ringKrullDim (Stalk (σ r)) := hσ r
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ = q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim (S ⧸ P.1) := Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Reducedness
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))
theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)
theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)
variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]
theorem intCast_eq_iff (e : profCompl R ≃+* profCompl S) (i j : ℤ) :
    (i : R) = j ↔ (i : S) = j := by
  constructor
  · intro h
    apply faithfulCompletionMap_injective S
    simpa only [map_intCast] using congrArg (fun x : R ↦ e (faithfulCompletionMap R x)) h
  · intro h
    apply faithfulCompletionMap_injective R
    simpa only [map_intCast] using congrArg (fun x : S ↦ e.symm (faithfulCompletionMap S x)) h
end ProfiniteDomain.Reducedness
namespace ProfiniteDomain.Reducedness
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (Nat.succ_ne_zero u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)
theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))
end ProfiniteDomain.Reducedness
namespace ProfiniteDomain.RealPointMass
open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology
variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)
end ProfiniteDomain.RealPointMass
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass Filter Topology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem components_same_dimension [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (P : minimalPrimes S) :
    ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  have hft : (algebraMap (ZMod p) R).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [show (algebraMap (ZMod p) R).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ R from
      Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType (ZMod p) R := RingHom.finiteType_algebraMap.mp hft
  apply componentDimension_eq_of_sourceClosedDimensions e _ P
  intro m
  exact Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m.1
end ProfiniteDomain.PrimeEndgame
namespace ProfiniteDomain.ArithmeticInvariants
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
noncomputable def finiteFieldPointsFromResidues (A K : Type*) [CommRing A] [Field K] [Finite K] :
    ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) ≃ (A →+* K) := by
  classical
  let assemble : ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) → (A →+* K) :=
    fun x => x.2.comp (Ideal.Quotient.mk x.1.1)
  have kernel (m : MaximalSpectrum A) (u : (A ⧸ m.1) →+* K) :
      RingHom.ker (assemble ⟨m, u⟩) = m.1 := by
    let := Ideal.Quotient.field m.1
    exact (RingHom.ker_comp_of_injective _ u.injective).trans Ideal.mk_ker
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := MaximalSpectrum.ext
      ((kernel m u).symm.trans ((congrArg RingHom.ker h).trans (kernel n v)))
    subst n
    have huv : u = v := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h x
    cases huv
    rfl
  · intro f
    let : Finite (A ⧸ (RingHom.ker f)) := Finite.of_injective f.kerLift f.kerLift_injective
    let : IsDomain (A ⧸ (RingHom.ker f)) := (Ideal.Quotient.isDomain_iff_prime (RingHom.ker f)).mpr (RingHom.ker_isPrime f)
    let m : MaximalSpectrum A :=
      ⟨(RingHom.ker f), Ideal.Quotient.maximal_of_isField (RingHom.ker f) (Finite.isField_of_domain _)⟩
    refine ⟨⟨m, f.kerLift⟩, ?_⟩
    exact RingHom.ext fun x => f.kerLift_mk x
private def precomposeFieldPoint {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    (g : A ≃+* B) : (A →+* K) ≃ (B →+* K) where
  toFun f := f.comp g.symm.toRingHom
  invFun f := f.comp g.toRingHom
  left_inv f := RingHom.ext fun x => by simp
  right_inv f := RingHom.ext fun x => by simp
theorem finiteFieldPoints_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nonempty ((R →+* K) ≃ (S →+* K)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  let h (m : MaximalSpectrum R) :
      ((R ⧸ m.1) →+* K) ≃ ((S ⧸ (σ m).1) →+* K) :=
    precomposeFieldPoint (Classical.choice (hσ m).2)
  exact ⟨((finiteFieldPointsFromResidues R K).symm.trans (σ.sigmaCongr h)).trans
    (finiteFieldPointsFromResidues S K)⟩
theorem finiteFieldPoints_card_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nat.card (R →+* K) = Nat.card (S →+* K) := by
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact Nat.card_congr g
end ProfiniteDomain.ArithmeticInvariants
namespace ProfiniteDomain.FrobeniusCounts
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hn : N + 1 ≤ n := Nat.le_mul_of_pos_right _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega
end ProfiniteDomain.FrobeniusCounts
namespace ProfiniteDomain.PointBounds
theorem two_component_open_point_count_le
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [Finite F] (P Q : Ideal A) (b : A) (hb : b ∈ P) :
    Nat.card ((A ⧸ P) →ₐ[k] F) +
      Nat.card (Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F) ≤ Nat.card (A →ₐ[k] F) := by
  classical
  let X := (A ⧸ P) →ₐ[k] F
  let Y := Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F
  let U := principalOpenPoints (k := k) (K := F) (Ideal.Quotient.mk Q b)
  let i : X → (A →ₐ[k] F) := fun f => f.comp (Ideal.Quotient.mkₐ k P)
  let j : Y → (A →ₐ[k] F) := fun f => (U f).1.comp (Ideal.Quotient.mkₐ k Q)
  have hi : Function.Injective i := by
    intro f g h
    exact Ideal.Quotient.algHom_ext k h
  have hj : Function.Injective j := by
    intro f g h
    apply U.injective
    exact Subtype.ext (Ideal.Quotient.algHom_ext k h)
  have sep (f : X) (g : Y) : i f ≠ j g := by
    intro heq
    have h := DFunLike.congr_fun heq b
    change f (Ideal.Quotient.mk P b) = (U g).1 (Ideal.Quotient.mk Q b) at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact (U g).2 h.symm
  have hinj : Function.Injective (Sum.elim i j) := by
    rintro (f | g) (f' | g') heq
    · exact congrArg Sum.inl (hi heq)
    · exact (sep f g' heq).elim
    · exact (sep f' g heq.symm).elim
    · exact congrArg Sum.inr (hj heq)
  letI : Finite (A →ₐ[k] F) := finite_algHom_points
  letI : Finite X := Finite.of_injective i hi
  letI : Finite Y := Finite.of_injective j hj
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective (Sum.elim i j) hinj
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.FiniteExtensions
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]
end ProfiniteDomain.FiniteExtensions
namespace ProfiniteDomain.PrimeEndgame
open FrobeniusCounts
theorem domain_of_equal_periodic_points
    (k R S : Type) [Field k] [Finite k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    [IsDomain R] [Nontrivial S] [IsReduced S] (d : ℕ) (hd : ringKrullDim R = d)
    (dims : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (same : ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      Nat.card (R →ₐ[k] F) = Nat.card (S →ₐ[k] F))
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = d → ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ,
        ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (orbitContribution r (Module.finrank k F) : ℝ)| ≤ 1/4) : IsDomain S := by
  classical
  apply (RealPointMass.isDomain_iff_reduced_one_component S).2
  obtain ⟨P⟩ : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨P, ?_⟩⟩
  intro Q
  by_contra hne
  have hPQ : ¬ P.1 ≤ Q.1 := by
    intro hpq
    apply hne
    exact Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.1.1, bot_le⟩ hpq) hpq)
  obtain ⟨b, hbP, hbQ⟩ : ∃ b : S, b ∈ P.1 ∧ b ∉ Q.1 := by
    by_contra! h
    exact hPQ h
  letI : P.1.IsPrime := P.property.1.1
  letI : Q.1.IsPrime := Q.property.1.1
  let c := Ideal.Quotient.mk Q.1 b
  have hc : c ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let T := Localization.Away c
  letI : IsDomain T := IsLocalization.Away.isDomain T hc
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := S ⧸ Q.1) (A := T) inferInstance inferInstance
  obtain ⟨r, hr, U, hU⟩ := period R hd
  obtain ⟨s, hs, V, hV⟩ := period (S ⧸ P.1) (dims P)
  obtain ⟨t, ht, W, hW⟩ := period T
    ((PointBounds.ringKrullDim_away_eq_of_affine_domain k (S ⧸ Q.1) c hc).trans (dims Q))
  let N := max 1 (max U (max V W))
  obtain ⟨n, hn, gap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  obtain ⟨F, iF, aF, finF, hdeg, hsize⟩ := FiniteExtensions.exists_extension k n hpos
  letI : Field F := iF
  letI : Algebra k F := aF
  letI : Finite F := finF
  have hlarge : N ≤ Nat.card F := by
    rw [hsize]
    letI := Fintype.ofFinite k
    have hcard : 1 < Nat.card k := by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := k))
    exact hn.trans (Nat.lt_pow_self hcard).le
  have hu := hU F (((le_max_left U _).trans (le_max_right 1 _)).trans hlarge)
  have hv := hV F ((((le_max_left V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  have hw := hW F ((((le_max_right V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  rw [hdeg, same F] at hu
  rw [hdeg] at hv hw
  have hsplit := PointBounds.two_component_open_point_count_le (k := k) (F := F) P.1 Q.1 b hbP
  have hsplit' : (Nat.card ((S ⧸ P.1) →ₐ[k] F) : ℝ) + Nat.card (T →ₐ[k] F) ≤
      Nat.card (S →ₐ[k] F) := by exact_mod_cast hsplit
  have sep := div_le_div_of_nonneg_right hsplit' (show 0 ≤ (Nat.card F : ℝ)^d by positivity)
  rw [add_div] at sep
  have gap' : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast gap
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, (abs_le.mp hw).1]
end ProfiniteDomain.PrimeEndgame
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229
def primeFieldPointsEquiv (p : ℕ) (A F : Type*) [CommRing A] [CommRing F]
    [Algebra (ZMod p) A] [Algebra (ZMod p) F] :
    (A →+* F) ≃ (A →ₐ[ZMod p] F) where
  toFun f := { f with commutes' := fun x =>
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
      (algebraMap (ZMod p) F)) x }
  invFun g := g.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl
private theorem finiteType_prime_subfield (p : ℕ) (A : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Algebra (ZMod p) A] : Algebra.FiniteType (ZMod p) A := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [show (algebraMap (ZMod p) A).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ A from
    Subsingleton.elim _ _]
  exact RingHom.finiteType_algebraMap.mpr inferInstance
theorem domain_of_prime_periodic_estimate
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p]
    (e : profCompl R ≃+* profCompl S)
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra (ZMod p) A]
      [Algebra.FiniteType (ZMod p) A] (d : ℕ), ringKrullDim A = d →
        ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Finite F],
          M ≤ Nat.card F → |(Nat.card (A →ₐ[ZMod p] F) : ℝ) / (Nat.card F : ℝ)^d -
            (FrobeniusCounts.orbitContribution r (Module.finrank (ZMod p) F) : ℝ)| ≤ 1/4) :
    IsDomain S := by
  classical
  have h01 := Reducedness.intCast_eq_iff e 0 1
  simp only [Int.cast_zero, Int.cast_one] at h01
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : R) ≠ 1) (h01.mpr h)⟩⟩
  have hzero := Reducedness.intCast_eq_iff e (p : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero] at hzero
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (hzero.mp (CharP.cast_eq_zero R p))
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra.FiniteType (ZMod p) R := finiteType_prime_subfield p R
  letI : Algebra.FiniteType (ZMod p) S := finiteType_prime_subfield p S
  letI : IsReduced S := Reducedness.reduced_of_completion_equiv_charP p e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  letI : m.IsMaximal := hm
  obtain ⟨d, height⟩ := Components.exists_uniform_maxHeight_of_finiteType_field (ZMod p) R
  have hd : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m,
      IsLocalization.AtPrime.ringKrullDim_eq_height m, height m hm] <;> rfl
  apply domain_of_equal_periodic_points (ZMod p) R S d hd (fun P => (components_same_dimension p e P).trans hd)
  · intro F _ _ _
    exact (Nat.card_congr (primeFieldPointsEquiv p R F)).symm.trans
      ((ArithmeticInvariants.finiteFieldPoints_card_eq e F).trans (Nat.card_congr (primeFieldPointsEquiv p S F)))
  · intro A _ _ _ _ hA
    exact period A d hA
end ProfiniteDomain.PrimeEndgame

end
section
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct
theorem geometric_affine_point_threshold
    (k B : Type) [Field k] [Finite k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ)
    (hd : ringKrullDim B = (n : WithBot ℕ∞) + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε := by
  apply geometric_point_threshold_of_generic_models k B n hd
  intro K _ _ _ _ A _ _ z hz
  letI : Algebra.IsGeometricallyIrreducible k K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae k K
      (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k)).out 3 4).mp
        (inferInstance : IrreducibleSpace (PrimeSpectrum (K ⊗[k] AlgebraicClosure k)))
  exact exists_affine_point_threshold_of_transcendental k K A hz
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229
theorem prime_characteristic_domain_transfer
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (domain : IsDomain R) : IsDomain S := by
  letI := domain
  apply domain_of_prime_periodic_estimate p R S e
  intro A _ _ _ _ d hd
  obtain ⟨r, hr, hp⟩ := PointBounds.integral_periodic_threshold_of_geometric (ZMod p) A d hd
    (fun E B _ _ _ _ _ _ n => PointBounds.geometric_affine_point_threshold E B n)
  obtain ⟨M, hM⟩ := hp (1/4) (by norm_num)
  refine ⟨r, hr, M, fun F _ _ _ hF => ?_⟩
  have h := hM F hF
  split_ifs at h <;> simpa [FrobeniusCounts.orbitContribution, *] using h
end ProfiniteDomain.PrimeEndgame

end
#print axioms ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer
