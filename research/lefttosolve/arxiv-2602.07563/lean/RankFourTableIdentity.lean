import RankFourTable
import RankFourFormula

noncomputable section

open scoped BigOperators

namespace WastlundRankFourTableIdentity

open WastlundRankFourFormula WastlundRankFourTable

/-- Homogenize only the spectral variable. This permits a disk automorphism
without dividing by any polynomial in the spectral parameter. -/
def hom (m n t u : ℂ) : ℂ :=
  falling m n * (m*n*u-3*t)*(m*(n-1)*u-2*t)*(m*(n-2)*u-t)*
    ((m-1)*n*u-2*t)*((m-1)*(n-1)*u-t)*((m-2)*n*u-t) +
    g2 m n*t^2*u^4 + g3 m n*t^3*u^3 + g4 m n*t^4*u^2 + (22*falling m n)*t^5*u

theorem homogenize (m n z t u : ℂ) (ht : z*u = t) :
    hom m n t u = u^6 * rawNumerator m n z := by
  subst t
  unfold hom rawNumerator jansonRaw
  ring

/-- The 49 certified shapes are precisely the coefficients at powers of the
real dimension offsets, after the rank-four disk automorphism. -/
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 32000 in
theorem evaluated (X Y w : ℂ) :
    hom (X+4) (Y+4) (43*((X+4)*(Y+4))*(1+2*w)) (160*(2+w)) =
       4*((X+4)*(Y+4))^4 * combined X Y w := by
  unfold hom falling g2 g3 g4
  norm_num [combined, Fintype.sum_prod_type, Fin.sum_univ_succ, component,
    WastlundRankFourSeparator.shape, alphaZ, betaZ, tailZ, data,
    r0, r1, r2, r3, r4, r5, r6, t00, t01, t02, t03, t04, t05, t06, t10, t11, t12, t13, t14, t15, t16, t20, t21, t22, t23, t24, t25, t26, t30, t31, t32, t33, t34, t35, t36, t40, t41, t42, t43, t44, t45, t46, t50, t51, t52, t53, t54, t55, t56, t60, t61, t62, t63, t64, t65, t66]
  <;> ring

end WastlundRankFourTableIdentity
