# A rank-three elliptic logarithm reduction for six consecutive integers

Let G(T)=(T−1)(T−9)(T−25), and take (a,b)=(1,2),(1,5),(1,10),(2,5). For an original pair write X=(2n+7)², Y=(2m+7)² and aG(Y)=bG(X). Then 64 times each six-term block product is G(X) or G(Y). This note develops a single two-stage bound for the four elliptic curves. The rank, basis, short logarithm and Albanese map must be verified for the actual curves before the bound can be applied. Finite terminal checks use the resulting bound on the doubled center sqrt(X).

Use the integral elliptic model

    E_ab: W²=T³−8ab T²+5a²b²T+a²b²(9b²+32ab+9a²),

with polarization L=2[O] and the differential dT/(2W). Its three two-torsion roots e_i are algebraic integers of absolute value <130001 because the three cubic coefficients have magnitude <130000. Under level-two theta coordinates the fourth powers of the even theta constants are, projectively up to unit phases, the differences e_i−e_j. These relations are unaffected by a translation of the quadratic term. All three differences are integral and their infinite-place magnitudes are <270000. Thus the Euclidean level-two theta height is bounded by (1/4)log270000+log2<4. The comparison in Pazuki, Corollary 1.3(1), in dimension one gives |hΘ−h_F/2|≤24 log4·log(max(hΘ,1)+2), so |h_F|<200 in the metric used by Gaudron.

Write P for the image of the integral point, Pα for the image of the chosen real point on the line at infinity, and P=Σn_iG_i in the full integral torsion-free basis of E(Q). The cubic field degree is three since none of b/a has rational cube root. The ordinary coefficient vector ranks are r=3. Use the signed Abel logarithm v from Pα to P. The model-specific differential identity gives |v|≤4/X for X≥100. The hypotheses for the following numerical calculation are hhat_L(P)≤1000(1+log X), λmin of the Gram for L above 10⁻⁶, hhat_L(2G_i), hhat_L(2Pα)<10⁶, and Pα−Q nontorsion for every Q∈E(Q). Here hhat_L is the canonical height asymptotic to the projective x-coordinate height. If another normalization gives a canonical height asymptotic to half the x-height, it must be doubled for the L used here.

For the differential specified above, take the logarithms u₁,u₂,u₃,u₄ of 2G₁,2G₂,2G₃,2Pα and a primitive real period Ω. The real relation is 2v=Σ n_i u_i−u₄+mΩ. Use the analytic bounds |u_i|,|Ω|,|Ω|⁻¹≤1000, Hermitian coefficient for L at most 10⁶, and all five fixed squared L-norms at most 10⁶. Let β=(n₁,n₂,n₃,−1,m), T₀=log X. The height and eigenvalue bounds imply ||n||₂<32000 sqrt(1+T₀); the period identity gives ||β||∞<10¹¹ sqrt(1+T₀).

Apply Gaudron's (2006) Theorem 3.1 to E⁵ over its cubic field, with g=5,t=1, L_i=L, additive point zero, and H=0 in formula (14). The split integral row φ from β has a right inverse through its −1 coordinate. The image of (2G₁,2G₂,2G₃,2Pα,0) is 2(P−Pα), which is nontorsion by hypothesis. For a connected algebraic subgroup V×B in the vector group times E⁵, either φ(B)=E or φ(B)=0 because E is simple. Thus whenever V+dφ(Lie B) is proper, the subgroup contains no nonzero multiple of the fixed endpoint. This verifies hypothesis (1). Hypothesis (2) fails since the period has zero exponential, so y=1. The tangent quotient identifies with Lie E integrally after semistable extension by the split row. Its archimedean metric is divided by ||β||₂, hence the quotient height equals −h_F(E)+(1/2)log(π/2)+log||β||₂ by Gaudron (23). The distance to the graph is ||2v||_L/(sqrt(2)||β||₂)≤8000/X, and is positive.

Choose e=exp(1), D=3 and all log a_i=10⁷. This dominates the five fixed heights and e²||u_i||²/D. The integer a in (9) is <1000, and the quotient and zero additive point allow log b=3(250+log(1+T₀)). Thus with K=60^468·1000·(1+3·1000·10⁷)^5<10^888 equation (14) gives

    T₀≤12+K(1750+3log(1+T₀)).

Using the tangent to log at B=6·10^888, log(1+T₀)≤log B+(1+T₀)/B−1, gives T₀<10^893. All five integer coefficients therefore have magnitude below 10^500. The exact rational comparisons are checked by cutoff.py.

## Lattice reduction

Given five true intervals for the real logs and period, attach to each of five identity rows the nearest integer to Q times the interval midpoint, verifying error ≤1 at both endpoints. For ||β||∞≤B and X≥8Q/B the final residual has magnitude at most 5B+8Q/X≤6B. The lattice length squared is at most 41B² and the vector is nonzero because of the pole coefficient. The exact integer verifier lattice.py checks a unimodular change of basis and the five leading Gram determinant ratios to certify that all nonzero lengths exceed this threshold. Each such test forces X<8Q/B.

The first choice is Q=2^12000 and B=10^500, yielding X<10^3120 if its minimum passes. The above height bound then makes all coefficients smaller than 10^13. At Q=2^280 and B=10^13 the final bound is X<10^73, hence sqrt(X)<10^37. Each case still requires its actual primary arithmetic, signed periods, and both lattice tests.

[Gaudron, Theorem 3.1 and formulas (8), (9), (14), (23)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf). [Pazuki, Corollary 1.3](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf). [Guàrdia, Jacobi Thetanullwerte, Periods of Elliptic Curves and Minimal Equations, Math. Res. Lett. 11 (2004)](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/2004/0011/0001/MRL-2004-0011-0001-a011.pdf).
