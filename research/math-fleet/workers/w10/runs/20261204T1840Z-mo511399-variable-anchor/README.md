# Three chords through a variable rational point

For the two prescribed six-sets with pairs (8,89), (4,17), and either (16,4870844) or (18,4870844), every rational common chord abscissa is excluded for a product of three distinct positive integral slopes. The common-point five-input control, obtained by taking 17 in the third pair, recovers the previous model. The general six-input question MO511399 remains unresolved.

## Fixed six and variable common point

For each pair write S_i=t_i+u_i and P_i=t_iu_i. Interpolate (P_i-hS_i)^2=mu P_i+nu S_i+K. If d is the determinant of the rows (P_i,S_i,1), write U=d mu, V=d nu and W=d K. The normalized cubic is 1+(A x+B x²+C x³)/D, where

    D=V²+4dh²W
    A=2UV−8dhW
    B=4dW+U²−4dh(V+hU)
    C=4d(V+hU).

The source regenerates these polynomials directly from the integer pairs using three-by-three determinants. Their derivation and the exclusion of a zero common ordinate for positive marks are in the inverse-chord-pencil checkpoint at 9d5189ed44b9f253aad8357b15bcaef7de1d9dfe.

If every integral slope is at least n then |D/C|≤1/n³, |A/C|≤3/n² and |B/C|≤3/n. Relaxing the upper bounds to 2/n³, 4/n² and 4/n gives three strict necessary polynomial inequalities. For sign + and −, substitute h=±u/(1−u), 0≤u<1; homogenize to degree eight. On each dyadic subinterval the source certifies that the Bernstein coefficients of at least one necessary polynomial are all nonpositive. Subdivision uses integer de Casteljau addition. The recorded terminal cells give full covers of both half-lines. For both six-mark cases this excludes n=2; the minimum slope must be 1. The corresponding homogeneous quartic a³D−a²A+aB−C has no projective root modulo 13 and 23 respectively, hence no rational root. For the control the minimum slope is below 4. Four rational roots for slope 1 exhaust the quartic by exact division; slopes 2 and 3 are excluded modulo 23 and 11. Exactly one rational root gives positive integer coefficients; h=779/46, F=(1+x)(1+55x)(1+276x), at five distinct marks.

## Varying the coefficients and the six input marks

For four abscissae through which a single signed quadratic passes, each integral slope s necessarily satisfies y²=∏(1+x_j s) by evaluation at the branch point −1/s in the quadratic-square minus quartic identity. This follows for two pairs with the same chord sum by taking their two lines through the common point: their signed sum of divisors is zero, or equivalently taking the unique quadratic through the four points after reversing the signs of one pair. For a direct elementary derivation, let the two lines be l1,l2, both through R=(h,k); write g_i=(x−t_i)(x−u_i). Then l1²−l2²=C0(x−h)(g2−g1) on the cubic, where C0 is the leading coefficient. The linear polynomial l1−l2 vanishes at h, so l1+l2 is a constant multiple of g2−g1. A common quadratic interpolant through the first pair on l1 and the second on −l2 is then obtained by adding a multiple of g1 to l1. Its square minus F is its curvature squared times g1 g2. The sign and curvature follow by matching these two polynomials at their four distinct roots.

The two dual quartics on (4,8,17,89) and (8,17,89,4870844) each start with s=0,1,55,276. With x=x_0 and d=∏_{j>0}(x−x_j), set U=dx/(1+xs), V=x³dy/(1+xs)². Then V²=∏(U−e_j), where e_j=−d x x_j/(x−x_j). We generated signed generator sums with sum of absolute coefficients at most six, added every rational two-torsion point and verified the positive integral outputs directly. The resulting 400 and 1,120 finite rational abscissae yielded precisely the three known positive integral slopes. Affine rebasing of those dual point sets produced only the known models.

A second construction allows both slopes and marks to vary. Choose any three finite nonzero dual slopes as prospective cubic branch roots −1/s_i and try each branch pole and each sign. To normalize all four input marks, if L is the smallest transformed branch root then g=gcd(x_j−L) over every mark must exceed the branch-root spread. The other two roots must therefore lie in [L,L+g); candidate chart origins are exactly among L+g/k for positive integral k<g/spread. This gives a pruned finite search with exact integer normalization and direct square tests. We made no assumption that the rows of the original rational factor matrix multiply to squares. At generator radius three, across 216 and 360 oriented pole charts, exactly one rebasing per point set attained the required four positive inputs and three integral slopes. Each gave its original model. No interval was capped. The pilot does not exhaust the dual groups or possible six-mark models.

Run node fixed-six.cjs and node dual-pilot.cjs. Each outputs the corresponding JSON verbatim; both are standalone and use only BigInt arithmetic apart from exact small-integer loop indexing.
