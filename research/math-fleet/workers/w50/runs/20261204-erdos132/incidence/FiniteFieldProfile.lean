import CoefficientProfile

namespace Erdos132.FiniteFieldProfile

open Polynomial
open scoped BigOperators
noncomputable section

/-- A nonvanishing algebraic label has an integral Bezout certificate.
The constant on the right need not be a unit in Z. Its prime divisors
are precisely the exceptional characteristics this certificate excludes. -/
theorem integral_bezout (θ : ℝ) (hθ : IsIntegral ℤ θ) (g : ℤ[X])
    (hg : aeval θ g ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ A B : ℤ[X],
      A * minpoly ℤ θ + B * g = C d := by
  let f := minpoly ℤ θ
  let F := f.map (algebraMap ℤ ℚ)
  let G := g.map (algebraMap ℤ ℚ)
  have hF : Irreducible F :=
    ((minpoly.monic hθ).irreducible_iff_irreducible_map_fraction_map).1
      (minpoly.irreducible hθ)
  have hFzero : aeval θ F = 0 := by
    change aeval θ (f.map (algebraMap ℤ ℚ)) = 0
    rw [← Polynomial.aeval_eq_aeval_map
      (IsScalarTower.algebraMap_eq ℤ ℚ ℝ).symm f θ]
    exact minpoly.aeval ℤ θ
  have hGnz : aeval θ G ≠ 0 := by
    change aeval θ (g.map (algebraMap ℤ ℚ)) ≠ 0
    rw [← Polynomial.aeval_eq_aeval_map
      (IsScalarTower.algebraMap_eq ℤ ℚ ℝ).symm g θ]
    exact hg
  have hnot : ¬ F ∣ G := by
    rintro ⟨q,hq⟩
    apply hGnz
    rw [hq,map_mul,hFzero,zero_mul]
  obtain ⟨a,b,hab⟩ := hF.coprime_iff_not_dvd.mpr hnot
  obtain ⟨d,A,hd,hA⟩ := CoefficientProfile.lift_polynomial (R := ℤ) a
  obtain ⟨e,B,he,hB⟩ := CoefficientProfile.lift_polynomial (R := ℤ) b
  refine ⟨d*e, mul_ne_zero (fun hz => hd (by simp [hz]))
    (fun hz => he (by simp [hz])), C e * A, C d * B, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  change (C e * A * f + C d * B * g).map (algebraMap ℤ ℚ) =
    (C (d*e)).map (algebraMap ℤ ℚ)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hA,hB,map_mul]
  change C (algebraMap ℤ ℚ e) * (C (algebraMap ℤ ℚ d)*a) * F +
    C (algebraMap ℤ ℚ d) * (C (algebraMap ℤ ℚ e)*b) * G =
    C (algebraMap ℤ ℚ d) * C (algebraMap ℤ ℚ e)
  linear_combination C (algebraMap ℤ ℚ d) * C (algebraMap ℤ ℚ e) * hab

/-- Every pair of unequal labels has a certificate. For a common large
characteristic, EVERY root of the defining polynomial preserves the
equality profile, not just a selected favorable root. This formulation
also works with arbitrary ring homomorphisms out of Z[X]. -/
theorem profile_at_all_roots {I : Type*} [Fintype I]
    (θ : ℝ) (hθ : IsIntegral ℤ θ) (P : I → ℤ[X]) :
    ∃ threshold : ℕ, ∀ (K : Type) [Field K] (ev : ℤ[X] →+* K),
      ev (minpoly ℤ θ) = 0 →
      (∀ d : ℤ, d ≠ 0 → d.natAbs < threshold → ev (C d) ≠ 0) →
      ∀ i j : I, ev (P i) = ev (P j) ↔ aeval θ (P i) = aeval θ (P j) := by
  classical
  have hc (i j : I) : ∃ d : ℤ, d ≠ 0 ∧
      (aeval θ (P i) ≠ aeval θ (P j) →
        ∃ A B : ℤ[X], A * minpoly ℤ θ + B * (P i - P j) = C d) := by
    by_cases h : aeval θ (P i) = aeval θ (P j)
    · exact ⟨1,one_ne_zero,fun hn => (hn h).elim⟩
    · obtain ⟨d,hd,A,B,hAB⟩ := integral_bezout θ hθ (P i-P j)
        (by simpa only [map_sub,sub_ne_zero] using h)
      exact ⟨d,hd,fun _ => ⟨A,B,hAB⟩⟩
  choose d hd hcert using hc
  let b : I × I → ℕ := fun u => (d u.1 u.2).natAbs
  let T : ℕ := (∑ u, b u) + 1
  refine ⟨T, ?_⟩
  intro K _ ev hr hsmall i j
  constructor
  · intro he
    by_contra hn
    obtain ⟨A,B,hAB⟩ := hcert i j hn
    have hbound : (d i j).natAbs < T := by
      have hh : b (i,j) ≤ ∑ u, b u :=
        Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))
      exact Nat.lt_succ_of_le hh
    have heval := congrArg ev hAB
    simp only [map_add,map_mul,map_sub,hr,he,sub_self,mul_zero,zero_add] at heval
    exact hsmall (d i j) (hd i j) hbound heval.symm
  · intro he
    have hz : aeval θ (P i-P j) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨q,hq⟩ := (minpoly.isIntegrallyClosed_dvd_iff hθ (P i-P j)).mp hz
    have hv := congrArg ev hq
    simp only [map_sub,map_mul,hr,zero_mul] at hv
    exact sub_eq_zero.mp hv

/-- In a field of characteristic p, every nonzero integer of magnitude
less than p remains nonzero. This is checked via the prime field, not via
any attempted reduction of the real numbers themselves. -/
theorem small_cast_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] (d : ℤ) (hd : d ≠ 0) (hb : d.natAbs < p) :
    (d : K) ≠ 0 := by
  have hz : (d : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
    exact hd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hb))
  intro h
  apply hz
  apply (algebraMap (ZMod p) K).injective
  simpa using h

/-- For every sufficiently large prime there is an actual specialization
in its algebraic closure. It preserves the complete equality pattern;
all roots satisfy the same separation guarantee. No real-order claim
is made in positive characteristic. -/
theorem all_large_prime_realization {I : Type*} [Fintype I]
    (θ : ℝ) (hθ : IsIntegral ℤ θ) (P : I → ℤ[X]) :
    ∃ T : ℕ, ∀ p : ℕ, T ≤ p → ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ z : AlgebraicClosure (ZMod p),
        aeval z (minpoly ℤ θ) = 0 ∧
        ∀ i j : I, aeval z (P i) = aeval z (P j) ↔
          aeval θ (P i) = aeval θ (P j) := by
  obtain ⟨T,hT⟩ := profile_at_all_roots θ hθ P
  refine ⟨T,?_⟩
  intro p hpT hp
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f := minpoly ℤ θ
  have hm : f.Monic := minpoly.monic hθ
  have hf1 : f ≠ 1 := by
    intro h
    have hzero : aeval θ f = 0 := minpoly.aeval ℤ θ
    rw [h, map_one] at hzero
    exact one_ne_zero hzero
  have hdeg : 0 < f.natDegree := hm.natDegree_pos.mpr hf1
  have hdeg' : 0 < (f.map (algebraMap ℤ K)).natDegree := by
    rw [hm.natDegree_map]
    exact hdeg
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℤ K))
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdeg'))
  have hz' : aeval z f = 0 := by
    change (f.map (algebraMap ℤ K)).eval z = 0 at hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hz
  refine ⟨z,hz',?_⟩
  apply hT K (aeval z).toRingHom hz'
  intro d hd hb
  change aeval z (C d) ≠ 0
  simpa only [Polynomial.aeval_C, eq_intCast] using
    (small_cast_ne_zero p K d hd (lt_of_lt_of_le hb hpT))

end
end Erdos132.FiniteFieldProfile

#print axioms Erdos132.FiniteFieldProfile.integral_bezout
#print axioms Erdos132.FiniteFieldProfile.profile_at_all_roots
#print axioms Erdos132.FiniteFieldProfile.small_cast_ne_zero
#print axioms Erdos132.FiniteFieldProfile.all_large_prime_realization
