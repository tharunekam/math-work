import MannSectorStar
import ThirtyStarAngles

open scoped BigOperators ComplexConjugate Classical

namespace Erdos132.StarEight
open Erdos132.Mann Erdos132.StarReflection Erdos132.ThirtyStarSieve

private theorem coords {x : ℂ} (h : ‖x‖=1) : x.re*x.re+x.im*x.im=1 := by
  simpa [Complex.normSq_apply,h] using Complex.normSq_eq_norm_sq x

private theorem re_lt_one {x : ℂ} (h : ‖x‖=1) (ne : x≠1) : x.re<1 := by
  have a : x.re≤1 := by simpa [h] using Complex.re_le_norm x
  refine lt_of_le_of_ne a fun e => ne ?_
  have im : x.im=0 := by nlinarith [coords h,sq_nonneg x.im]
  exact Complex.ext (by simpa using e) (by simpa using im)

/-- The side constraint is a Cartesian norm identity, valid on the entire
unit circle outside 1. No sign convention for the complex argument is used. -/
theorem opposite_sides {b q : ℂ} (hb : ‖b‖=1) (hq : ‖q‖=1) (b1 : b≠1)
    (q1 : q≠1) (length : ‖1-b-q‖≤1) : b.im*q.im<0 := by
  have small := pow_le_pow_left₀ (norm_nonneg _) length 2
  rw [←Complex.normSq_eq_norm_sq] at small
  norm_num [Complex.normSq_apply] at small
  have br := re_lt_one hb b1
  have qr := re_lt_one hq q1
  nlinarith [coords hb,coords hq,mul_pos (sub_pos.mpr br) (sub_pos.mpr qr)]

private theorem eta30 {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (b q eta : ℂ) (bt : b^n=1) (qt : q^n=1) (et : eta^n=1)
    (br : (1/2:ℝ)<b.re) (qr : (1/2:ℝ)<q.re)
    (equation : 1-b-q=eta*conj (1-b-q)) (b30 : b^30=1) (q30 : q^30=1) :
    eta^30=1 := by
  have hb := Complex.norm_eq_one_of_pow_eq_one bt hn.ne'
  have hq := Complex.norm_eq_one_of_pow_eq_one qt hn.ne'
  have lh (i) : (left b q i)^n=1 := by fin_cases i <;> simp [left,even.neg_pow,bt,qt]
  have rh (i) : (right b q eta i)^n=1 := by
    fin_cases i <;> simp [right,div_pow,even.neg_pow,bt,qt,et]
  have leftval : (∑ i,left b q i)=1-b-q := by simp [Fin.sum_univ_succ,left] <;> ring
  have eq : (∑ i,left b q i)=∑ i,right b q eta i := by
    simp_rw [reflect hb hq]
    rw [←Finset.mul_sum,←map_sum,leftval]
    exact equation
  have tagL (i) : (left b q i)^30=1 := by fin_cases i <;> simp [left,b30,q30]
  have tagR (i) : (right b q eta i)^30=eta^30 := by
    fin_cases i <;> simp [right,div_pow,b30,q30]
  by_contra bad
  have fiber := row_sums hn hz (left b q) (right b q eta) lh rh eq 6 (by simp) 1
  have p : primeProduct 6=30 := by decide
  simp only [p,tagL,tagR,if_true,bad,if_false,Finset.sum_const_zero,leftval] at fiber
  have real := congrArg Complex.re fiber
  simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at real
  linarith

/-- Complete sharp classification, recording both oriented ray exponents
and the doubled direction in the canonical regular 30-gon. -/
theorem classified {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (b q eta : ℂ) (bt : b^n=1) (qt : q^n=1) (et : eta^n=1)
    (br : (1/2:ℝ)<b.re) (qr : (1/2:ℝ)<q.re) (b1 : b≠1) (q1 : q≠1)
    (length : ‖1-b-q‖≤1) (reflection : 1-b-q=eta*conj (1-b-q)) :
    b*q=1 ∨ ∃ j k : ℤ,∃ s : ℕ, (j,k,s)∈eight ∧ standard^j=b ∧
      standard^k=q ∧ standard^s=eta := by
  by_cases mirror : b*q=1
  · exact .inl mirror
  right
  have tors := (SectorStar.mirror_or_thirtieth hn even hz b q eta bt qt et br qr b1 q1
    length reflection).resolve_left mirror
  have ep := eta30 hn even hz b q eta bt qt et br qr reflection tors.1 tors.2
  obtain ⟨j,jmem,jpower,jpos⟩ := signed_chart tors.1 br b1
  obtain ⟨k,kmem,kpower,kpos⟩ := signed_chart tors.2 qr q1
  obtain ⟨s,lim,spower⟩ := standard_root.eq_pow_of_pow_eq_one ep
  have nz : standard≠0 := standard_root.ne_zero (by decide)
  have ne : j+k≠0 := by
    intro e
    apply mirror
    rw [←jpower,←kpower,←zpow_add₀ nz,e,zpow_zero]
  have ij := opposite_sides (Complex.norm_eq_one_of_pow_eq_one bt hn.ne')
    (Complex.norm_eq_one_of_pow_eq_one qt hn.ne') b1 q1 length
  have j0 : j≠0 := by intro e; apply b1; simpa [e] using jpower.symm
  have k0 : k≠0 := by intro e; apply q1; simpa [e] using kpower.symm
  have side : j*k<0 := by
    by_cases jp : 0<j
    · have bx := jpos.mp jp
      have qi : q.im<0 := by
        by_contra! nonneg
        exact (not_lt_of_ge (mul_nonneg bx.le nonneg)) ij
      have notPos := mt kpos.mp (not_lt.mpr qi.le)
      exact mul_neg_of_pos_of_neg jp (by omega)
    · have bi : b.im≤0 := le_of_not_gt (mt jpos.mpr jp)
      have qi : 0<q.im := by
        by_contra! nonpos
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos bi nonpos)) ij
      exact mul_neg_of_neg_of_pos (by omega) (kpos.mpr qi)
  have zin : conj standard=standard⁻¹ := by
    apply mul_left_cancel₀ nz
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one standard_root.pow_eq_one (by decide),
      one_pow,Complex.ofReal_one,mul_inv_cancel₀ nz]
  have conjugate (h : ℤ) : conj (standard^h)=standard^(-h) := by
    rw [map_zpow₀,zin,inv_zpow',zpow_neg]
  have relation : 1+standard^((s:ℤ)-j)+standard^((s:ℤ)-k) =
      standard^j+standard^k+standard^(s:ℤ) := by
    rw [←jpower,←kpower,←spower,map_sub,map_sub,map_one,conjugate,conjugate] at reflection
    rw [sub_eq_add_neg,sub_eq_add_neg,zpow_add₀ nz,zpow_add₀ nz,zpow_natCast]
    linear_combination reflection
  exact ⟨j,k,s,actual_eight standard_root j k s jmem kmem lim ne side relation,jpower,kpower,spower⟩

end Erdos132.StarEight

#print axioms Erdos132.StarEight.opposite_sides
#print axioms Erdos132.StarEight.classified
