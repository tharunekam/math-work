/-!
# Ordinary finite-field plane-curve estimates
This candidate extends the pinned elementary Stepanov bounds by including the
singular points, then combines both estimates. It contains no placeholders.
It has not yet been checked by Lean.
-/

section FleetWholePlaneBounds

open Polynomial
open scoped Polynomial.Bivariate

universe u

namespace Polynomial.Bivariate

/-- Add the singular points to the ordinary Frobenius upper bound. -/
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

/-- The upper estimate for every point of a monic absolutely irreducible plane curve. -/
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

/-- A uniform upper bound depending only on the total degree. -/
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

/-- The absolute point-count error is bounded by a degree-dependent multiple of sqrt(q). -/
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

#print axioms Polynomial.Bivariate.exists_card_all_frobenius_le_add_mul_sqrt
#print axioms Polynomial.Bivariate.exists_card_le_of_monic
#print axioms MvPolynomial.exists_card_zeroSet_le_of_absolutelyIrreducible
#print axioms MvPolynomial.exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible
