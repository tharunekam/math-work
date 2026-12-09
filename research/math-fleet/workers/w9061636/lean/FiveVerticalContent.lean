import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- Normalize a nonzero hyperelliptic coordinate numerator A(x)+yB(x).
The same scalar divides both coefficient polynomials. Its primitive pair
has nonzero reduction at a prescribed nonunit uniformizer. -/
theorem common_vertical_content {R:Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (π:R) (hπ:¬IsUnit π) (A B:R[X]) (h:A≠0 ∨ B≠0) :
    let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
    ∃ (d:R) (U V:R[X]),d≠0 ∧ A=C d*U ∧ B=C d*V ∧
      (U.map q≠0 ∨ V.map q≠0) := by
  let I:=Ideal.span (Set.range A.coeff ∪ Set.range B.coeff)
  let d:=Submodule.IsPrincipal.generator I
  have dA (n:ℕ) : d∣A.coeff n := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    (Ideal.subset_span (Or.inl ⟨n,rfl⟩))
  have dB (n:ℕ) : d∣B.coeff n := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    (Ideal.subset_span (Or.inr ⟨n,rfl⟩))
  obtain ⟨U,hu⟩ := (C_dvd_iff_dvd_coeff d A).mpr dA
  obtain ⟨V,hv⟩ := (C_dvd_iff_dvd_coeff d B).mpr dB
  have hd : d≠0 := by
    intro e
    rcases h with H|H
    · exact H (by simpa only [e,C_0,zero_mul] using hu)
    · exact H (by simpa only [e,C_0,zero_mul] using hv)
  let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
  refine ⟨d,U,V,hd,hu,hv,?_⟩
  by_contra! bad
  have div (W:R[X]) (hw:W.map q=0) (n:ℕ) : π∣W.coeff n := by
    have z := congrArg (fun P=>(P:(R ⧸ Ideal.span ({π}:Set R))[X]).coeff n) hw
    rw [coeff_map,coeff_zero] at z
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp z)
  have smaller : I≤Ideal.span ({d*π}:Set R) := by
    apply Ideal.span_le.mpr
    rintro t (⟨n,rfl⟩|⟨n,rfl⟩)
    · rw [hu,coeff_C_mul]
      exact Ideal.mem_span_singleton.mpr (mul_dvd_mul_left d (div U bad.1 n))
    · rw [hv,coeff_C_mul]
      exact Ideal.mem_span_singleton.mpr (mul_dvd_mul_left d (div V bad.2 n))
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (smaller (Submodule.IsPrincipal.generator_mem I))
  have ez : 1=π*z := mul_left_cancel₀ hd (by
    change d*1=d*(π*z)
    rw [mul_one,←mul_assoc]
    exact hz)
  exact hπ (isUnit_iff_dvd_one.mpr ⟨z,ez⟩)

#print axioms common_vertical_content
end
end BealCM.FiveFibre.Normalization
