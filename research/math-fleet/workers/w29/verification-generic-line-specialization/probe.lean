import OMAStatements.S_mo_361229
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
/-! Polynomial irreducibility specialization prerequisite from AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125, Apache-2.0. The parameter specialization theorem below is new; two elementary coefficient-map proofs are adapted from its PlaneCurveSpecialization.lean under the same license. -/
-- Source: StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/PolynomialIrreducibility.lean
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
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ}
    (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] :=
  Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X
end ProfiniteDomain.GenericLine


namespace ProfiniteDomain.GenericLine
open Polynomial

universe w

/-- Mapping coefficients commutes with the bivariate coordinate identification. -/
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

/-- The generic polynomial coordinates satisfy their literal scaled-line equation. -/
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

/-- A single nonzero coefficient-ring element excludes all bad specializations of
the entire generic line equation. The degree bound is uniform over every target
field and every specialization of the parameter ring. -/
theorem exists_away_genericLine_absolutelyIrreducible
    {k D E : Type*} [CommRing k] [CommRing D] [IsDomain D] [Algebra k D]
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

#print axioms MvPolynomial.exists_away_irreducible_map
#print axioms ProfiniteDomain.GenericLine.genericLinePolynomialCoordinates_scaled
#print axioms ProfiniteDomain.GenericLine.exists_away_genericLine_absolutelyIrreducible
