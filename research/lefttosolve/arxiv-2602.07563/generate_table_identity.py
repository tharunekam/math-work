from pathlib import Path
p=Path(__file__).resolve().parents[1]/'wastlund-owner/lean/RankFourTableIdentity.lean'
tabs=', '.join(f't{i}{j}' for i in range(7) for j in range(7))
p.write_text('''import RankFourTable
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

/- The 49 certified shapes are precisely the coefficients at powers of the
real dimension offsets, after the rank-four disk automorphism. -/
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 32000 in
theorem evaluated (X Y w : ℂ) :
    hom (X+4) (Y+4) (43*((X+4)*(Y+4))*(1+2*w)) (160*(2+w)) =
       4*((X+4)*(Y+4))^4 * combined X Y w := by
  unfold hom falling g2 g3 g4
  norm_num [combined, Fintype.sum_prod_type, Fin.sum_univ_succ, component,
    WastlundRankFourSeparator.shape, alphaZ, betaZ, tailZ, data,
    r0, r1, r2, r3, r4, r5, r6, '''+tabs+''']
  <;> ring

end WastlundRankFourTableIdentity
''')
