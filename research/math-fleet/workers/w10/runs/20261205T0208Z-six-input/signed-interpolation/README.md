# All-height classification of the affine ordinate pencils on twelve five-mark examples

For the twelve published triples in `../published/table.json` and every choice of their ordinate signs, the construction below returns only the original triple. The coefficient heights, rational deformation parameter and test slope are unrestricted. The six-input problem remains open.

## Forms

For one source write F(X)=(1+aX)(1+bX)(1+cX), take the five distinct positive inputs x_i and choose y_i with y_i²=F(x_i). Simultaneous reversal of signs is absorbed by changing the sign of the parameter, so keep y_1 positive. Put w_i=1/∏_{j≠i}(x_i−x_j). Choose the nonzero affine h in the kernel of the linear functional h↦Σ w_i h(x_i)y_i. This kernel is one dimensional. If both Σw_i y_i and Σw_i x_i y_i vanished, the unique interpolating polynomial for the y_i would have degree at most two: zero fourth divided difference first gives degree at most three, and the second identity then kills the cubic coefficient. Its square would agree with F at five points, forcing a cubic to be a polynomial square. This is impossible.

Interpolate h(x_i)y_i by H of degree at most three and clear all denominators in h and H with the same scalar. Every member F_s=F+2sH+s²h² has F_s(x_i)=(y_i+s h(x_i))². A valid normalization has K²=F_s(0)>0, K rational, and F_s/K²=(1+AX)(1+BX)(1+CX) with A,B,C distinct positive integers. The rational ordinate at each known input is then an integer, because its square is an integer. An irrational real parameter cannot produce five integral ordinates after a common rescaling: the vectors (y_i) and (h(x_i)) are linearly independent over the rationals. Thus two suitable nonzero ordinates give a rational linear-fractional expression for s from their rational ratio. The projective member at parameter infinity has degree at most two.

## Lower slopes

For each positive candidate slope m≤10000 the necessary branch equation is at most quadratic in s. After evaluation at −1/m and multiplication by m³ it is

    m(m h₀−h₁)² s² + 2(m³ H₀−m² H₁+m H₂−H₃)s + (m−a)(m−b)(m−c) = 0.

All rational roots were checked, including linear degeneracies. All 192 forms and 1,920,000 slope tests gave 928 rational parameter occurrences. The 464 occurrences with s=0 recover the twelve known coefficient triples and their original ordinates. Of the 464 occurrences with nonzero s, 461 fail positive rational-square normalization at the origin; the other three give nonintegral symmetric coefficients. The incidence count includes parameter repetitions at different tested slopes. No new model required a Pell projection. The existing completed projections cover each of the twelve unchanged examples through x≤10²⁵⁰.

For a separate arithmetic check, H²−Fh² vanishes at all five marks, so it is exactly (L₁X+L₀)∏(X−x_i) with L₁=H₃². At slope m the integer discriminant divided by four is (L₁−mL₀)∏(1+mx_i). The verifier uses this factorization to independently recover every rational parameter occurrence and checks each recorded rejection or valid model.

## All larger slopes

Let B_j(s)=[X^j]F_s. If all three positive slopes exceed M=10000, all four B_j are strictly positive. Their ratios to B₃ are the elementary symmetric functions of the three reciprocal slopes. Hence M B₂<3B₃, M² B₁<3B₃, and M³ B₀<B₃. All seven positivity conditions are strict and their defining polynomials in s have degree at most two.

The 192 exact rational sign charts have 2,667 open cells in total. Every cell has at least one nonpositive defining polynomial. At each boundary one defining polynomial vanishes. This excludes every real parameter in the larger-slope case. The independent verifier constructs the distinct real quadratic or linear root descriptors, certifies a bijection with the disjoint isolation intervals using rational square comparisons, and checks a failed inequality on each complementary interval. Its arithmetic does not rely on the root-isolation implementation that generated the certificate.

## Reproduction

Run `python hunt.py`, `python large_slopes.py`, then `python audit.py`. The first script accepts a smaller bound for diagnostics; the complete receipt uses 10000. Only the certificate generator needs SymPy. The verifier uses the Python standard library. The form, parameter and sign-cell JSONL files can be restored from the supplied compressed archive. All exact normalized ordinates appear in summary.json. This argument concerns this particular five-mark deformation; it places no restriction on general ordinate changes or unrelated six-mark sets.
