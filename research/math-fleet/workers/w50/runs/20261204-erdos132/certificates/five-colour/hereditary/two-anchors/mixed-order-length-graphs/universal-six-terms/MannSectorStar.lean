import MannReflection

/-! The strict sixty-degree bound is equivalently Re(z)>1/2 on the unit
circle. This presentation avoids branches of the complex argument. -/

open scoped BigOperators ComplexConjugate
namespace Erdos132.SectorStar
open Erdos132.StarReflection Erdos132.ThreeFibers

private theorem coordinate {u : ℂ} (h : ‖u‖=1) : u.re*u.re+u.im*u.im=1 := by
  have sq := Complex.normSq_eq_norm_sq u
  simpa [Complex.normSq_apply,h] using sq

private theorem gap {u : ℂ} (h : ‖u‖=1) (re : (1/2:ℝ)<u.re) : ‖1-u‖<1 := by
  have sq := Complex.normSq_eq_norm_sq (1-u)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    zero_sub] at sq
  have pos := norm_nonneg (1-u)
  by_contra! large
  nlinarith [coordinate h, mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) large]

private def Safe (u v : ℂ) : Prop := u+v≠0 ∧ ‖u+v‖≠1

private theorem good_rows {b q : ℂ} (hb : ‖b‖=1) (hq : ‖q‖=1)
    (br : (1/2:ℝ)<b.re) (qr : (1/2:ℝ)<q.re) (b1 : b≠1) (q1 : q≠1) :
    Regular (left b q) := by
  have S01 : Safe 1 (-b) := by
    simpa only [Safe,sub_eq_add_neg] using
      (show (1-b≠0 ∧ ‖1-b‖≠1) from ⟨sub_ne_zero.mpr b1.symm,ne_of_lt (gap hb br)⟩)
  have S02 : Safe 1 (-q) := by
    simpa only [Safe,sub_eq_add_neg] using
      (show (1-q≠0 ∧ ‖1-q‖≠1) from ⟨sub_ne_zero.mpr q1.symm,ne_of_lt (gap hq qr)⟩)
  have gt : 1<‖b+q‖ := by
    have re := Complex.re_le_norm (b+q)
    rw [Complex.add_re] at re
    linarith
  have ne : b+q≠0 := by intro e; simp [e] at gt
  have S12 : Safe (-b) (-q) := by
    simpa only [Safe,←neg_add,neg_ne_zero,norm_neg] using
      (show (b+q≠0 ∧ ‖b+q‖≠1) from ⟨ne,ne_of_gt gt⟩)
  have rev {u v : ℂ} (s : Safe u v) : Safe v u := by simpa only [Safe,add_comm v u] using s
  constructor
  · intro i
    fin_cases i <;> simp [left,hb,hq]
  · intro i j ij
    change Safe (left b q i) (left b q j)
    fin_cases i <;> fin_cases j <;>
      first | exact (ij rfl).elim | exact S01 | exact S02 | exact S12 |
        exact rev S01 | exact rev S02 | exact rev S12

private theorem not_square_neg {u v : ℂ} (hu : ‖u‖=1)
    (ur : (1/2:ℝ)<u.re) (vr : (1/2:ℝ)<v.re) : u^2≠-v := by
  intro bad
  have real := congrArg Complex.re bad
  simp only [pow_two,Complex.mul_re,Complex.neg_re] at real
  have high := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1/2) ur
  nlinarith [coordinate hu]

private theorem not_same {b q : ℂ} (hb : ‖b‖=1) (b1 : b≠1)
    (length : ‖1-b-q‖≤1) : b≠q := by
  intro same
  subst q
  have bound := pow_le_pow_left₀ (norm_nonneg _) length 2
  rw [← Complex.normSq_eq_norm_sq] at bound
  norm_num [Complex.normSq_apply] at bound
  have upper : b.re≤1 := by simpa [hb] using Complex.re_le_norm b
  have x : b.re=1 := by nlinarith [coordinate hb]
  have y : b.im=0 := by nlinarith [coordinate hb,sq_nonneg b.im]
  apply b1
  apply Complex.ext <;> simp [x,y]

/-- Genuine short-relation conclusion for the two rays of a strict unit star.
The third-site phase is only required to be a finite rotation of the actual
common order; there is no preassigned thirtieth-root hypothesis. -/
theorem mirror_or_thirtieth {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) (b q eta : ℂ) (bt : b^n=1) (qt : q^n=1) (et : eta^n=1)
    (br : (1/2:ℝ)<b.re) (qr : (1/2:ℝ)<q.re) (b1 : b≠1) (q1 : q≠1)
    (length : ‖1-b-q‖≤1) (reflection : 1-b-q=eta*conj (1-b-q)) :
    b*q=1 ∨ b^30=1 ∧ q^30=1 := by
  have hb := Complex.norm_eq_one_of_pow_eq_one bt hn.ne'
  have hq := Complex.norm_eq_one_of_pow_eq_one qt hn.ne'
  have he := Complex.norm_eq_one_of_pow_eq_one et hn.ne'
  have B : b≠-1 := by intro e; norm_num [e] at br
  have Q : q≠-1 := by intro e; norm_num [e] at qr
  have b2 : b^2≠1 := by intro e; exact (sq_eq_one_iff.mp e).elim b1 B
  have q2 : q^2≠1 := by intro e; exact (sq_eq_one_iff.mp e).elim q1 Q
  have lr (i) : (left b q i)^n=1 := by fin_cases i <;> simp [left,even.neg_pow,bt,qt]
  have rr (i) : (right b q eta i)^n=1 := by
    fin_cases i <;> simp [right,div_pow,even.neg_pow,bt,qt,et]
  have L : (∑ i,left b q i)=1-b-q := by simp [Fin.sum_univ_succ,left] <;> ring
  have eq : (∑ i,left b q i)=∑ i,right b q eta i := by
    simp_rw [reflect hb hq]
    rw [←Finset.mul_sum,←map_sum,L]
    exact reflection
  rcases dichotomy hn hz b q eta hb hq he (good_rows hb hq br qr b1 q1)
      lr rr eq B Q (not_same hb b1 length) b2 q2 with short|mirror|ub|vq
  · exact .inr short
  · exact .inl mirror
  · exact (not_square_neg hb br qr ub).elim
  · exact (not_square_neg hq qr br vq).elim

end Erdos132.SectorStar

#print axioms Erdos132.SectorStar.mirror_or_thirtieth
