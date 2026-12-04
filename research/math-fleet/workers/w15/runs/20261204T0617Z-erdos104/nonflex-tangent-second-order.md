# Second-order nonflex tangent witness: residual parabola

Ordinary mathematics, exact rational certificate, independent review and formalization pending. This is not the unrestricted Erdős 104 proof.

Use the nonflex normal form of exceptional-cubic-generic-step-rigidity.md,
    F(x,y,h)= x h² + y² h - (a x³+b x²y+(a+1)xy²+b y³)/4.
In the h=1 chart at the metric point O, F_x(O)=1, and
    x=-y²+(b/4)y³-((a+1)/4)y⁴+O(y⁵).
The invariant elliptic differential is dy/F_x (up to a nonzero constant), by the regular residue differential of a smooth plane cubic. Normalize its local primitive t at O to have derivative 1 with respect to y. The primitive differs from the elliptic logarithm based at Q only by its additive constant. Since F_x=1-(a+1)y²/4+O(y³), its inverse coordinate gives
    y(t)=t-(a+1)t³/12+O(t⁴),
    x(t)=-t²+(b/4)t³-(a+1)t⁴/12+O(t⁵).
Thus for a small real step R with elliptic logarithm t at Q, the labels O+nR have precisely these expansions with t replaced by nt. Use n=3..7 and 8..12 for A and B. Relative to Q-origin the collinearity sum is 2O; the D labels are -(11+k)R. The nineteen incidences are exact.

Rescale the lines by (x,y,h)->(x/t²,y/t,h). In the truncated series ring Q[a,b][t]/(t³), the A and B coordinates are exactly
    [-n²+(b/4)n³t-(a+1)n⁴t²/12, n-(a+1)n³t²/12, 1].
Construct each D by the intersection of the dual joins for the first two cells of its diagonal, then divide by its second coordinate. This coordinate has nonzero constant term; the limiting D is [-(11+k):1:0]. All normal second coordinates are positive near t=0. The limiting configuration is the already audited nondegenerate conic-plus-line sample. All nineteen center incidences are checked through degree two. The 19x30 concurrency matrix M and its left kernel w, normalized by w_last=1, are the same as in the preceding note. Solve the kernel jet recursively using the fixed invertible 18-column minor of M(0) with the last row deleted:
    M0^T w1=-M1^T w0,
    M0^T w2=-M1^T w1-M2^T w0,
with last coordinates zero. These equalities hold for all columns in the exact tests. The analytic normalized kernel exists in a neighborhood by the earlier nondegenerate-core result.

Write N'=(x',y') and c'=(X,Y) for the rescaled normal and center. The actual metric representatives are N=(t²x',t y') and c=(t^-2 X,t^-1 Y). Consequently the normalized t³ stress contribution at each label is
    sqrt(y'²+t²x'²) * sum_e w_e alpha_(e,l) (X_e²+t²Y_e²).
The positive square root through t² is y'+t² x'(0)²/(2 y'(0)). Kernel covariance under this common invertible center-plane transform and label representative normalization is as in exceptional-flex-all-parameters.md. The stress coefficient is for the chosen rescaled alpha and normalized kernel, so nonvanishing is sufficient in the fixed actual metric.

The exact result for the constant-positive orientation words of the three families, in A,B,D order, is
    (F_A,F_B,F_D) = (1,-2,1) * ((2-a+3b²/4)/840) * t² + O(t³)
for the normalized t³ stresses. To see why finite rational evaluations certify the parameter identity rather than merely samples: each input coefficient at order 0 is rational independent of a,b; the first-order coefficients belong to Q b; the second-order coefficients belong to span_Q{1,a,b²}. This filtration is closed under additions, products and inverses of series with nonzero rational constant terms, including the normal square-root formula and the kernel recursion using the rational matrix M0. The values at (0,0),(1,0),(0,1) uniquely determine every second-order coefficient, and (0,1) determines the first-order coefficient. The seven exact evaluations in the script include four redundant controls. Evaluation at a singular parameter is legitimate here because only the polynomial jet expressions with fixed nonzero constant denominators are evaluated, not the analytic elliptic group at a singular cubic. The script also rechecks that the only leading-order zero A words are the two constant words; this leading test is parameter independent.

Therefore for every smooth real nonflex normal form with a != 2+3b²/4, all 32 A-family stress words are nonzero for sufficiently small positive t. The 30 nonconstant words have nonzero limit; the two constant words have the displayed nonzero quadratic coefficient with opposite signs. This strengthens the generic nonflex result: the residual parameter locus for this witness is contained in the explicit parabola a=2+3b²/4. There is no claim of vanishing of the exact stress on that parabola; compute higher-order terms or use a different witness there.

On each qualifying fixed cubic, the degree-2128 even A-family sign product evaluated at A=O+3R, B=O+8R, D_k=-(11+k)R is a nonzero rational function of R (choose a fixed minor nonzero at a nondegenerate small step). Translation does not change elliptic map degree. The common chart divisor bound is 3*1780=5340 by the same sample multiples as the flex note. Thus at most 11,368,860 complex steps are excluded by this witness including chart zeros. For other steps, the preceding character decomposition, sign-product fiber bound and overlap argument give the same fixed-metric local rigidity conclusion for admissible full smooth group-law grids of dimension at least 65,372,165. This result depends on the previous ordinary-mathematics lemmas; it is not a new Lean theorem. Neither the density forcing nor a controlled geometric scale for arbitrary rich circles follows.

Reproduction: python check-nonflex-tangent-second-order.py, SymPy 1.14.0, exit 0. Source SHA256 250a5df8fc4ac0c44dd3f073c2fa9e7b331fe9879cf6dfb86a0178a04f2813bc; stdout SHA256 789c2b564d80f0c8cef125cb4b1523008e5d17f42974f30c278c1495f89dda5b. The exact source and output are recorded alongside this note. No new Lean declaration or official full-target check.
