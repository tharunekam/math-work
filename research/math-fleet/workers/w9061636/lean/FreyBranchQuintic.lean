import KummerEisenstein
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic

open Polynomial

namespace BealCM

section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Here a = -12Y and X = 5k in the integral Frey model. -/
noncomputable def branchSextic (k a : R) : R[X] :=
  X ^ 6 + C (50 * k) * X ^ 3 - C a * X + C (125 * k ^ 2)

private theorem eval_branchSextic (k a u : R) :
    (branchSextic k a).eval u = u ^ 6 + 50*k*u^3 - a*u + 125*k^2 := by
  simp [branchSextic]

private theorem branch_monic (k a : R) : (branchSextic k a).Monic := by
  unfold branchSextic
  monicity!

/-- Simple-root Hensel at the origin. The root lifts a further two powers beyond mod 5
because the constant coefficient is 125k² and the linear coefficient is a unit. -/
theorem exceptional_branch_root [HenselianRing R (Ideal.span ({5} : Set R))]
    (k a : R) (ha : IsUnit a) :
    ∃ r : R, (branchSextic k a).IsRoot r ∧ (125 : R) ∣ r := by
  let I : Ideal R := Ideal.span {5}
  have h₀ : (branchSextic k a).eval 0 ∈ I := by
    rw [eval_branchSextic]
    change _ ∈ Ideal.span {5}
    rw [Ideal.mem_span_singleton]
    refine ⟨25*k^2, ?_⟩
    ring
  have hd : (branchSextic k a).derivative.eval 0 = -a := by
    simp [branchSextic, derivative_add, derivative_sub, derivative_mul]
  have hu : IsUnit (Ideal.Quotient.mk I ((branchSextic k a).derivative.eval 0)) := by
    rw [hd]
    exact ha.neg.map (Ideal.Quotient.mk I)
  obtain ⟨r,hr,hr₀⟩ := HenselianRing.is_henselian (I := I)
    (branchSextic k a) (branch_monic k a) 0 h₀ hu
  have hd₅ : (5 : R) ∣ r := Ideal.mem_span_singleton.mp (by simpa [I] using hr₀)
  obtain ⟨v,hv⟩ := hd₅
  have hF : r ^ 6 + 50*k*r^3 - a*r + 125*k^2 = 0 := by
    simpa [IsRoot, eval_branchSextic] using hr
  have har : (125 : R) ∣ a*r := by
    refine ⟨125*v^6 + 50*k*v^3 + k^2, ?_⟩
    rw [hv] at hF ⊢
    linear_combination -hF
  obtain ⟨w,hw⟩ := har
  obtain ⟨unit,hunit⟩ := ha
  refine ⟨r,hr, ⟨↑(unit⁻¹)*w, ?_⟩⟩
  calc
    r = ↑(unit⁻¹) * (a*r) := by rw [← hunit]; simp
    _ = _ := by rw [hw]; ring

/-- The quotient for r = 25s differs coefficientwise from the Kummer quintic by 25. -/
private noncomputable def quotientError (k s : R) : R[X] :=
    C s * X^4 + C (25*s^2) * X^3 + C (625*s^3+2*k) * X^2 +
    C (15625*s^4+50*k*s) * X + C (390625*s^5+1250*k*s^2)

noncomputable def branchQuintic (k a s : R) : R[X] :=
  X^5 - C a + C (25 : R) * quotientError k s

private theorem quotient_monic (k a s : R) : (branchQuintic k a s).Monic := by
  unfold branchQuintic quotientError
  monicity!

private theorem quotient_degree (k a s : R) : (branchQuintic k a s).natDegree = 5 := by
  unfold branchQuintic quotientError
  compute_degree!

private theorem division_identity (k a s : R) :
    branchSextic k a = (X - C (25*s)) * branchQuintic k a s +
      C ((branchSextic k a).eval (25*s)) := by
  simp only [branchSextic, branchQuintic, quotientError, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, map_mul, map_pow, map_add, map_sub, C_ofNat]
  ring

/-- The translated genuine branch quintic is Eisenstein by comparison, coefficient by
coefficient modulo 25, with the translated Kummer polynomial. -/
private theorem branch_eisenstein (k a s : R) (hp : Prime (5 : R))
    (h₅ : (5 : R) ∣ a^5-a) (h₂₅ : ¬ (25 : R) ∣ a^5-a) :
    ((taylor a) (branchQuintic k a s)).IsEisensteinAt (Ideal.span ({5} : Set R)) := by
  let I : Ideal R := Ideal.span {5}
  have he := translated_eisenstein a hp h₅ h₂₅
  have hm : ((taylor a) (branchQuintic k a s)).Monic := by
    change ((taylor a) (branchQuintic k a s)).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact quotient_monic k a s
  have ht : (taylor a) (branchQuintic k a s) =
      translatedQuintic a + C 25 * (taylor a) (quotientError k s) := by
    simp [branchQuintic, translatedQuintic, taylor_mul]
  have hdeg : ((taylor a) (branchQuintic k a s)).natDegree = 5 := by
    rw [natDegree_taylor, quotient_degree]
  have hbase : (translatedQuintic a).natDegree = 5 := by
    rw [translatedQuintic, natDegree_taylor, natDegree_X_pow_sub_C]
  apply hm.isEisensteinAt_of_mem_of_notMem (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  · intro n hn
    rw [hdeg] at hn
    rw [ht, coeff_add, coeff_C_mul, Ideal.mem_span_singleton]
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (he.mem (by rwa [hbase]))
    refine ⟨v + 5*((taylor a) (quotientError k s)).coeff n, ?_⟩
    rw [hv]
    ring
  · intro hc
    have hq : (25 : R) ∣ ((taylor a) (branchQuintic k a s)).coeff 0 := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
      convert hc using 1 <;> norm_num
    obtain ⟨v,hv⟩ := hq
    rw [ht, coeff_add, coeff_C_mul] at hv
    apply he.notMem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨v - ((taylor a) (quotientError k s)).coeff 0, ?_⟩
    linear_combination hv

/-- Existence of the rational branch and a quintic irreducible over the base
ring; the stronger translated Eisenstein certificate is returned as part of the result. -/
theorem branch_sextic_factor [HenselianRing R (Ideal.span ({5} : Set R))]
    (k a : R) (ha : IsUnit a) (hp : Prime (5 : R))
    (h₅ : (5 : R) ∣ a^5-a) (h₂₅ : ¬ (25 : R) ∣ a^5-a) :
    ∃ (r : R) (Q : R[X]), (125 : R) ∣ r ∧ Q.Monic ∧ Q.natDegree = 5 ∧
      branchSextic k a = (X - C r) * Q ∧
      ((taylor a) Q).IsEisensteinAt (Ideal.span ({5} : Set R)) ∧ Irreducible Q := by
  obtain ⟨r,hr,hdiv⟩ := exceptional_branch_root k a ha
  obtain ⟨z,hz⟩ := hdiv
  let s : R := 5*z
  have hrs : 25*s = r := by rw [hz]; dsimp [s]; ring
  let Q := branchQuintic k a s
  have hf : branchSextic k a = (X - C r) * Q := by
    have hd := division_identity k a s
    rw [hrs] at hd
    have hz₀ : (branchSextic k a).eval r = 0 := hr
    simpa [Q,hz₀] using hd
  have he := branch_eisenstein k a s hp h₅ h₂₅
  have hm : ((taylor a) Q).Monic := by
    change ((taylor a) Q).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact quotient_monic k a s
  have hd : 0 < ((taylor a) Q).natDegree := by
    rw [natDegree_taylor]; change 0 < (branchQuintic k a s).natDegree
    rw [quotient_degree]; decide
  exact ⟨r,Q,⟨z,hz⟩,quotient_monic k a s,quotient_degree k a s,hf,he,
    (MulEquiv.irreducible_iff (taylorEquiv a)).mp
      (he.irreducible (Ideal.isPrime_span_singleton_of_prime hp) hm.isPrimitive hd)⟩

end


local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem registered_parameter_unit (y : ℤ)
    (hc : y^4 % 25 = 11 ∨ y^4 % 25 = 21) :
    IsUnit (((-12*y : ℤ) : ℤ_[5])) := by
  by_contra h
  have hd₅ := (PadicInt.norm_lt_one_iff_dvd (((-12*y : ℤ) : ℤ_[5]))).mp
      (PadicInt.not_isUnit_iff.mp h)
  have hint : (5 : ℤ) ∣ -12*y := by
    have hi := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 (-12*y)).mp (by simpa using hd₅)
    simpa using hi
  obtain ⟨w,hw⟩ := hint
  have hd : (5 : ℤ) ∣ y := ⟨5*y+2*w, by linarith⟩
  obtain ⟨z,hz⟩ := hd
  have hd₄ : (25 : ℤ) ∣ y^4 := ⟨25*z^4, by rw [hz]; ring⟩
  have hm := Int.emod_eq_zero_of_dvd hd₄
  omega

/-- The registered fourth-power clause determines the factorization type of the
actual signed Frey sextic over the 5-adic field: one rational root and an
irreducible quintic whose translate is Eisenstein over the integers. -/
theorem registered_frey_five_adic_factor (k y : ℤ)
    (hc : y^4 % 25 = 11 ∨ y^4 % 25 = 21) :
    ∃ (r : ℤ_[5]) (Q : Polynomial ℤ_[5]), (125 : ℤ_[5]) ∣ r ∧ Q.Monic ∧
      Q.natDegree = 5 ∧ branchSextic (k : ℤ_[5]) (-12*(y : ℤ_[5])) = (X-C r)*Q ∧
      ((taylor (-12*(y : ℤ_[5]))) Q).IsEisensteinAt (Ideal.span ({5} : Set ℤ_[5])) ∧
      Irreducible (Q.map (algebraMap ℤ_[5] ℚ_[5])) := by
  let ai : ℤ := -12*y
  let a : ℤ_[5] := (ai : ℤ_[5])
  have ha : IsUnit a := registered_parameter_unit y hc
  have hab : a = -12*(y : ℤ_[5]) := by simp [a,ai]
  obtain ⟨h₅,h₂₅⟩ := shifted_constant_exact y hc
  have h₅' : (5 : ℤ_[5]) ∣ a^5-a := by
    have hi := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 (ai^5-ai)).mpr (by simpa [ai] using h₅)
    simpa [a] using hi
  have h₂₅' : ¬ (25 : ℤ_[5]) ∣ a^5-a := by
    intro hd
    apply h₂₅
    have hi := (PadicInt.pow_p_dvd_int_iff (p := 5) 2 (ai^5-ai)).mp
      (by norm_num [a] at hd ⊢ <;> simpa using hd)
    simpa only [show (5 : ℤ)^2 = 25 by decide, ai] using hi
  letI : HenselianRing ℤ_[5] (Ideal.span ({5} : Set ℤ_[5])) := by
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 5)]
    infer_instance
  obtain ⟨r,Q,hr,hm,hd,hf,he,hq⟩ := branch_sextic_factor (k : ℤ_[5]) a ha
      (by simpa using (PadicInt.prime_p (p := 5))) h₅' h₂₅'
  refine ⟨r,Q,hr,hm,hd,?_,?_,(hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[5])).mp hq⟩
  · simpa only [hab] using hf
  · simpa only [hab] using he

#print axioms registered_frey_five_adic_factor

#print axioms exceptional_branch_root
#print axioms branch_sextic_factor
end BealCM
