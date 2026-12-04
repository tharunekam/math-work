import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial
open scoped BigOperators

noncomputable def carlitzMonicEquiv (n : ℕ) :
    {f : Polynomial (ZMod 2) // f.Monic ∧ f.natDegree=n} ≃ (Fin n → ZMod 2) :=
  (Polynomial.monicEquivDegreeLT (R := ZMod 2) n).trans (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv

end

section

open Polynomial
open scoped BigOperators

noncomputable def carlitzMonics (n : ℕ) : Finset (Polynomial (ZMod 2)) := by
  classical
  exact (Finset.univ.image (fun v : Fin n → ZMod 2 => ((carlitzMonicEquiv n).symm v).1)).filter
    (fun f => f.coeff 0=1)

end

section

open Polynomial
open scoped BigOperators

def carlitzBit (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

end

section

open Polynomial
open scoped BigOperators

noncomputable def carlitzWeight (f : Polynomial (ZMod 2)) : ℤ := carlitzBit (f.nextCoeff+f.coeff 1)

end

section

open Polynomial
open scoped BigOperators

noncomputable def carlitzCoeff (n : ℕ) : ℤ := ∑ f ∈ carlitzMonics n, carlitzWeight f

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_mem_monics {n : ℕ} {f : Polynomial (ZMod 2)} :
    f ∈ carlitzMonics n ↔ f.Monic ∧ f.natDegree=n ∧ f.coeff 0=1 := by
  classical
  constructor
  · intro h
    obtain ⟨hx,h0⟩ := Finset.mem_filter.mp h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨((carlitzMonicEquiv n).symm v).2.1,((carlitzMonicEquiv n).symm v).2.2,h0⟩
  · rintro ⟨hf,hn,h0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_,h0⟩
    let g : {f : Polynomial (ZMod 2) // f.Monic ∧ f.natDegree=n} := ⟨f,hf,hn⟩
    exact ⟨carlitzMonicEquiv n g,Finset.mem_univ _,congrArg Subtype.val ((carlitzMonicEquiv n).symm_apply_apply g)⟩

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_monics_zero : carlitzMonics 0 = {1} := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hn,h0⟩
    have h := f.as_sum_range_C_mul_X_pow' (n := 1) (by omega)
    simpa [Finset.sum_range_succ,h0] using h
  · rintro rfl
    simp

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_monics_one : carlitzMonics 1 = {1+X} := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_singleton]
  constructor
  · rintro ⟨hf,hn,h0⟩
    have h1 : f.coeff 1=1 := by rw [←hn,coeff_natDegree,hf]
    have h := f.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    simpa [Finset.sum_range_succ,h0,h1] using h
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · monicity
    · compute_degree
    · simp

end

section

open Polynomial
open scoped BigOperators

noncomputable def carlitzQuad (b : ZMod 2) : Polynomial (ZMod 2) := 1+C b*X+X^2

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_quad_data (b : ZMod 2) : (carlitzQuad b).Monic ∧ (carlitzQuad b).natDegree=2 ∧
    (carlitzQuad b).coeff 0=1 ∧ (carlitzQuad b).coeff 1=b := by
  unfold carlitzQuad
  refine ⟨?_,?_,?_,?_⟩
  · monicity
  · compute_degree
  · simp
  · simp [coeff_X_pow]

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_monics_two : carlitzMonics 2 = Finset.univ.image carlitzQuad := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_image]
  constructor
  · rintro ⟨hf,hn,h0⟩
    have h2 : f.coeff 2=1 := by rw [←hn,coeff_natDegree,hf]
    refine ⟨f.coeff 1,Finset.mem_univ _,?_⟩
    have h := f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    simpa [carlitzQuad,Finset.sum_range_succ,h0,h2] using h.symm
  · rintro ⟨b,_,rfl⟩
    exact ⟨(carlitz_quad_data b).1,(carlitz_quad_data b).2.1,(carlitz_quad_data b).2.2.1⟩

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_weight_one : carlitzWeight 1 = 1 := by
  simp [carlitzWeight,carlitzBit,Polynomial.nextCoeff]

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_coeff_low : carlitzCoeff 0=1 ∧ carlitzCoeff 1=1 ∧ carlitzCoeff 2=2 := by
  classical
  unfold carlitzCoeff
  rw [carlitz_monics_zero,carlitz_monics_one,carlitz_monics_two]
  have h1 : carlitzWeight (1+X)=1 := by
    have hd : (1+X : Polynomial (ZMod 2)).natDegree=1 := by compute_degree
    simp [carlitzWeight,Polynomial.nextCoeff,hd,carlitzBit]
  have hw (b : ZMod 2) : carlitzWeight (carlitzQuad b)=1 := by
    have hd := (carlitz_quad_data b).2.1
    simp [carlitzWeight,Polynomial.nextCoeff,hd,CharTwo.add_self_eq_zero,carlitzBit]
  have hinj : Function.Injective carlitzQuad := by
    intro b c h
    exact ((carlitz_quad_data b).2.2.2).symm.trans ((congrArg (fun f : Polynomial (ZMod 2) => f.coeff 1) h).trans (carlitz_quad_data c).2.2.2)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp [carlitz_weight_one,h1,hw]

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_bit_add (a b : ZMod 2) : carlitzBit (a+b) = carlitzBit a*carlitzBit b := by
  fin_cases a <;> fin_cases b <;> decide

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_x_toggle {n : ℕ} (hn : 3 ≤ n) {f : Polynomial (ZMod 2)} (hf : f ∈ carlitzMonics n) :
    f+X ∈ carlitzMonics n ∧ carlitzWeight (f+X) = -carlitzWeight f := by
  obtain ⟨hmo,hd,h0⟩ := carlitz_mem_monics.mp hf
  have hlt : (X : Polynomial (ZMod 2)).degree < f.degree := by
    rw [degree_X,degree_eq_natDegree hmo.ne_zero,hd]
    exact_mod_cast (show 1 < n by omega)
  have hnew : (f+X).natDegree=n := (natDegree_add_eq_left_of_degree_lt hlt).trans hd
  refine ⟨carlitz_mem_monics.mpr ⟨hmo.add_of_left hlt,hnew,by simp [h0]⟩,?_⟩
  have hnc : (f+X).nextCoeff = f.nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < (f+X).natDegree),
      nextCoeff_of_natDegree_pos (by omega : 0 < f.natDegree),hnew,hd,coeff_add]
    rw [coeff_X,if_neg (by omega),add_zero]
  unfold carlitzWeight
  rw [hnc,coeff_add,coeff_X_one,←add_assoc,carlitz_bit_add]
  have h1 : carlitzBit 1 = -1 := by decide
  rw [h1]
  ring

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_coeff_high {n : ℕ} (hn : 3 ≤ n) : carlitzCoeff n=0 := by
  classical
  have hs : (carlitzMonics n).image (fun f => f+X) = carlitzMonics n := by
    ext f
    constructor
    · rintro h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
      exact (carlitz_x_toggle hn hg).1
    · intro hf
      exact Finset.mem_image.mpr ⟨f+X,(carlitz_x_toggle hn hf).1,CharTwo.add_cancel_right f X⟩
  have hh : carlitzCoeff n = -carlitzCoeff n := by
    unfold carlitzCoeff
    calc
      _=∑ f ∈ (carlitzMonics n).image (fun f => f+X), carlitzWeight f := by rw [hs]
      _=∑ f ∈ carlitzMonics n, carlitzWeight (f+X) := Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)
      _=∑ f ∈ carlitzMonics n, -carlitzWeight f :=
        Finset.sum_congr rfl (fun f hf => (carlitz_x_toggle hn hf).2)
      _=_ := Finset.sum_neg_distrib
  omega

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_coeff_exact (n : ℕ) : carlitzCoeff n =
    if n=0 then 1 else if n=1 then 1 else if n=2 then 2 else 0 := by
  rcases n with _|n
  · exact carlitz_coeff_low.1
  rcases n with _|n
  · exact carlitz_coeff_low.2.1
  rcases n with _|n
  · exact carlitz_coeff_low.2.2
  simpa using carlitz_coeff_high (n := n+3) (by omega)

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_weight_mul {f g : Polynomial (ZMod 2)} (hf : f.Monic) (hg : g.Monic)
    (hf0 : f.coeff 0=1) (hg0 : g.coeff 0=1) :
    carlitzWeight (f*g) = carlitzWeight f * carlitzWeight g := by
  unfold carlitzWeight
  rw [hf.nextCoeff_mul hg, Polynomial.mul_coeff_one,hf0,hg0,one_mul,mul_one,← carlitz_bit_add]
  congr 1
  abel

end

section

open Polynomial
open scoped BigOperators

theorem carlitz_weight_pow {f : Polynomial (ZMod 2)} (hf : f.Monic) (hf0 : f.coeff 0=1)
    (k : ℕ) : carlitzWeight (f^k) = carlitzWeight f ^ k := by
  induction k with
  | zero => simp [carlitz_weight_one]
  | succ k ih =>
    have hc (j : ℕ) : (f^j).coeff 0 = 1 := by
      induction j with
      | zero => simp
      | succ j hj => rw [pow_succ,Polynomial.mul_coeff_zero,hj,hf0,one_mul]
    rw [pow_succ,pow_succ,carlitz_weight_mul (hf.pow k) hf (hc k) hf0,ih]

end

section

open Polynomial IntermediateField Module

theorem carlitz_rank_quotient {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] (x : L) :
    finrank (ZMod 2)⟮x⟯ L = finrank (ZMod 2) L / (minpoly (ZMod 2) x).natDegree := by
  have h := Module.finrank_mul_finrank (ZMod 2) (ZMod 2)⟮x⟯ L
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 2) x)] at h
  rw [←h,Nat.mul_div_cancel_left _ (minpoly.natDegree_pos (IsIntegral.of_finite (ZMod 2) x))]

end

section

open Polynomial IntermediateField Module

theorem carlitz_reciprocal_minpoly_dvd {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x : L} (hx : x ≠ 0) : minpoly (ZMod 2) x⁻¹ ∣ (minpoly (ZMod 2) x).reverse := by
  let _ : Invertible x := invertibleOfNonzero hx
  apply minpoly.dvd
  change eval₂ (algebraMap (ZMod 2) L) x⁻¹ (minpoly (ZMod 2) x).reverse = 0
  have h := (eval₂_reverse_eq_zero_iff (algebraMap (ZMod 2) L) x (minpoly (ZMod 2) x)).mpr
    (minpoly.aeval (ZMod 2) x)
  simpa only [invOf_eq_inv] using h

end

section

open Polynomial IntermediateField Module

theorem carlitz_inverse_minpoly_degree {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x⁻¹).natDegree = (minpoly (ZMod 2) x).natDegree := by
  have h {y : L} (hy : y ≠ 0) : (minpoly (ZMod 2) y⁻¹).natDegree ≤ (minpoly (ZMod 2) y).natDegree :=
    (natDegree_le_of_dvd (carlitz_reciprocal_minpoly_dvd hy)
      (fun h => minpoly.ne_zero (IsIntegral.of_finite (ZMod 2) y) (reverse_eq_zero.mp h))).trans
      (reverse_natDegree_le _)
  exact le_antisymm (h hx) (by simpa only [inv_inv] using h (inv_ne_zero hx))

end

section

open Polynomial IntermediateField Module

theorem carlitz_binary_monic {f : Polynomial (ZMod 2)} (hf : f ≠ 0) : f.Monic := by
  have hn : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  change f.leadingCoeff = 1
  generalize f.leadingCoeff = c at hn ⊢
  fin_cases c <;> simp_all

end

section

open Polynomial IntermediateField Module

theorem carlitz_inverse_minpoly {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x).reverse = minpoly (ZMod 2) x⁻¹ := by
  have hr : (minpoly (ZMod 2) x).reverse ≠ 0 :=
    fun h => minpoly.ne_zero (IsIntegral.of_finite (ZMod 2) x) (reverse_eq_zero.mp h)
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite (ZMod 2) x⁻¹))
    (carlitz_binary_monic hr) (carlitz_reciprocal_minpoly_dvd hx)
  rw [carlitz_inverse_minpoly_degree hx]
  exact reverse_natDegree_le _

end

section

open Polynomial IntermediateField Module

theorem carlitz_inverse_nextCoeff {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x⁻¹).nextCoeff = (minpoly (ZMod 2) x).coeff 1 := by
  have h := coeff_one_reverse (minpoly (ZMod 2) x⁻¹)
  rw [carlitz_inverse_minpoly (inv_ne_zero hx),inv_inv] at h
  exact h.symm

end

section

open Polynomial IntermediateField Module

theorem carlitz_bit_smul (j : ℕ) (b : ZMod 2) : carlitzBit (j • b) = carlitzBit b ^ j := by
  induction j with
  | zero => simp [carlitzBit]
  | succ j ih => rw [succ_nsmul,pow_succ,carlitz_bit_add,ih]

end

section

open Polynomial IntermediateField Module

theorem carlitz_trace_minpoly_weight {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    carlitzBit (Algebra.trace (ZMod 2) L (x+x⁻¹)) =
      carlitzWeight (minpoly (ZMod 2) x) ^ (finrank (ZMod 2) L / (minpoly (ZMod 2) x).natDegree) := by
  have hneg (v : ZMod 2) : -v=v := by fin_cases v <;> decide
  rw [map_add,trace_eq_finrank_mul_minpoly_nextCoeff (ZMod 2) x,
    trace_eq_finrank_mul_minpoly_nextCoeff (ZMod 2) x⁻¹,carlitz_rank_quotient x,
    carlitz_rank_quotient x⁻¹,carlitz_inverse_minpoly_degree hx,carlitz_inverse_nextCoeff hx,
    hneg,hneg,←mul_add,←nsmul_eq_mul,carlitz_bit_smul]
  rfl

end

end MathFleet.W23.A401119
