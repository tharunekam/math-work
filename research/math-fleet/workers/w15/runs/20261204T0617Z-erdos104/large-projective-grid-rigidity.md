# Uniform large projective grids have a rigid 5-by-5 window

**Ordinary mathematical theorem.** Let m>=344069. Take the projective image, in a real affine chart, of the m-by-m grid of lines x=i, y=j, x+y=k, 0<=i,j<m and 0<=k<=2m-2. Assume all m^2 grid intersections are finite and all 4m-1 named support lines have pairwise nonparallel nonzero normals. For every assignment of orientation signs to the normals, the ordered 4m-1 unit-normal points on the unit circle have a neighborhood with the following property: if all m^2 prescribed triples A_i,B_j,E_(i+j) lie on unit circles, then every prescribed circle is the same circle. The threshold is an intentionally conservative degree bound, not sharp. The neighborhood depends on the entire chart and on m. No density-to-projective-grid extraction theorem is asserted.

More quantitatively, if r=m-4, at most 344064*r of the r^2 translated 5-by-5 windows can have vanishing metric stress for *any* orientation assignment. Thus for r>=688128 at least half the windows have nonzero stress simultaneously for every orientation choice. This overcomes the genuine exceptional 5-by-5 metrics found in grid-metric-exceptional-splitting.md by passing to a larger finite grid.

## 1. Make the translated 5-by-5 stress an algebraic function

Fix any one admissible projective matrix M for the large grid. Use continuous variables a,b for the lower-left corner of a window. On its 19 stressed cells 0<=i,j<=4, 2<=i+j<=6 write

    (X_ij,Y_ij,D_ij) = M(a+i,b+j,1),
    c_ij = (X_ij,Y_ij)/D_ij.

These three homogeneous coordinates are affine polynomials in a,b. Let the fifteen raw normals be the first two components of M^{-T} applied to (1,0,-(a+i)), (0,1,-(b+j)), and (1,1,-(a+b+k)), respectively. A common scaling of all homogeneous equations makes no difference. Denote the normals N_l, squared lengths Q_l=N_l dot N_l and the usual signs eta_l=+1 for A,B, -1 for E. Within this window write b_ij for the fixed stress coefficient array of (X-1)^2(Y-1)^2(X-Y)^2; the polynomial variables X,Y in this definition are formal indeterminates, not the homogeneous coordinates above.

For arbitrary orientation signs s_l, the metric forcing calculated in grid-metric-exceptional-locus.md can equivalently be written as

    F_s(a,b) = sum_l eta_l s_l R_l(a,b) sqrt(Q_l(a,b)),
    R_l = sum_(e incident to l) b_e (X_e^2+Y_e^2)/D_e.

Indeed the weighted constant normal component cancels, and the remaining tangential second moment is exactly this weighted squared-distance sum. This is the stress test directly in the fixed chart (with no extra affine metric deformation).

Let P(a,b)=product_e D_e over the 19 stressed cells. No D_e is the zero polynomial because M is invertible, and on the actual grid all these denominators are nonzero. Set A_l=eta_l P R_l. This is a real polynomial of total degree at most 20: each summand is a product of 18 affine denominator factors and a polynomial of degree at most two. Thus

    S_s(a,b) = P F_s(a,b) = sum_l s_l A_l(a,b) sqrt(Q_l(a,b)).

At least the coefficient A_A4 is not identically zero. In the outer row (4,0),(4,1),(4,2) write X_j=x+u j, Y_j=y+v j, D_j=d+e j. The weighted second difference of squared coordinates is

    R_A4 = 2[(ud-xe)^2+(vd-ye)^2]/[d(d+e)(d+2e)].

This follows by adding the two scalar three-cell identities from GridMetricSecondDifference.lean; it can also be checked directly by clearing denominators. For real a,b avoiding the finite union of denominator-zero lines, the images of those three different grid points are distinct, by invertibility of M. Hence the two squared quantities cannot both vanish. It follows that R_A4, and therefore A_A4, is nonzero as a rational function/polynomial. No positivity assumption on D_e was used.

## 2. The fifteen radical square classes are independent

Work over the rational function field K=R(a,b). The A-family normals have the form U_A+(a+i)V_A, with det(U_A,V_A)!=0: otherwise all actual A normals would be parallel. The B and E families have the same form with parameters b+j and a+b+k, respectively, and their two coefficient vectors are independent for the same reason.

Consequently each Q_l is an irreducible real quadratic polynomial in its indicated single parameter. The discriminant of |U+tV|^2 is -4 det(U,V)^2<0. Each remains irreducible in R[a,b], by extending the coordinate t to an invertible affine coordinate system in two variables. Within a family the shifted quadratics are not associates: their leading coefficients are the same positive number, and their linear coefficients differ by twice that leading coefficient times the nonzero shift difference. Across families they are not associates because their nonconstant variables have different directions a, b, a+b. In particular all fifteen Q_l are pairwise nonassociate irreducibles in the UFD R[a,b].

Their square classes in K*/(K*)^2 are independent: valuation at each Q_l is odd in a product including that factor and zero at it in a product excluding that factor. A nonempty product therefore cannot be a square in K. For completeness, adjoining these square roots yields a multiquadratic field of degree 2^15. Inductively, assume the products of the first h roots form a basis and their independent sign changes are automorphisms. If Q_(h+1) were a square x^2 in that field, every sign automorphism would send x to x or -x. The basis monomials have pairwise distinct sign characters, so the common eigenvector x must be a K-multiple of a single basis monomial. Squaring contradicts the square-class independence. Thus the next adjoining doubles the degree and preserves the independent sign automorphisms. The basis contains the fifteen individual square roots, so S_s is a nonzero element of the field for every orientation s, since A_A4!=0.

## 3. One polynomial simultaneously controls all sign assignments

In the polynomial ring with auxiliary variables z_l, form

    B(a,b,z) = product_(s : s_A4=+1) (sum_l s_l A_l(a,b) z_l).

There are 2^14=16384 factors. Changing any sign z_l for l!=A4 permutes the factors. Changing z_A4 takes every factor to the negative of the one with all the remaining signs reversed; since the number of factors is even the product is unchanged. Hence B is even separately in each z_l. Replace z_l^2 by Q_l(a,b), obtaining a real polynomial B0(a,b). Its total degree is at most

    d = (20+1)*2^14 = 344064,

because every factor contributes at most 20 to the (a,b)-degree and one auxiliary z, and substitution of a quadratic Q for z^2 does not increase the weighted total degree. B0 is nonzero: in the multiquadratic extension it is the product of the 16384 nonzero elements S_s.

For an actual translated window in the large grid, evaluate its positive real square roots. If its stress vanishes for any orientation, reverse all signs if necessary so that s_A4=+1. Then one factor of the product is zero; hence B0(a,b)=0. This implication is valid for every integer a,b with 0<=a,b<=m-5, independently of how the orientations of adjacent windows correlate.

A nonzero polynomial in two variables of total degree at most d has at most d*r zeros on an r-by-r product of distinct real numbers. To see this, write the polynomial in powers of a and let j be its degree in a; the leading coefficient in b has degree at most d-j. At most d-j rows can have zero leading coefficient (bound each by r points); in any other row there are at most j zeros. The bound follows, and is nontrivial when r>d. Thus at most d*r of the actual translated windows can have *any* orientation making the stress zero. For r>d there is at least one window with nonzero stress for every orientation. For r>=2d at least half the windows have that property.

## 4. From a rigid window to local rigidity of the whole grid

Fix the orientation signs of the full grid and suppose the asserted local coincidence failed. There would be a sequence of point configurations tending to the specified oriented unit-normal tuple, with all prescribed triples on unit circles and at least two centers distinct. Each triple is eventually noncollinear because its three limiting unit points are distinct. Each center tends to the common center zero by continuity of the circumcenter. Translate a reference center to zero, and set rho=max_e |C_e|>0. Passing to a subsequence, the normalized centers W_e=lim C_e/rho include zero and a vector of norm one.

The exact contact equation, divided by rho, gives the limiting lines with raw normals N_l and scaled heights H_l. To see the orientation signs correctly, multiply the corresponding unit-normal equation by s_l|N_l|. The raw normal relation N_Ai+N_Bj=N_E(i+j) implies H_Ai+H_Bj=H_E(i+j). For the full grid, consecutive differences satisfy H_A(i+1)-H_Ai = H_B(j+1)-H_Bj for all 0<=i,j<m-1, by comparing cells (i+1,j) and (i,j+1). Thus the solution space of heights is precisely three-dimensional (two initial heights and a common step). Translation height vectors and the original offsets span it, since the normals span the plane and the original supports are not all concurrent. Therefore W_e=U+sigma c^0_e with sigma!=0, because the reference and maximal normalized centers differ. In particular W_e differ on any two distinct cells.

By Section 3 choose one nonzero-stress 5-by-5 core window. Its 15 base points and 19 cells satisfy all the hypotheses of the actual local rigidity theorem in grid-metric-exceptional-locus.md: pairwise nonparallel raw normals, finite distinct grid cells, projective closure, and nonzero forcing in the *actual* given metric and orientation. The associated actual point tuples in the purported counterexample eventually lie in that window's local neighborhood. Thus all 19 named centers in the window are equal for sufficiently late members of the sequence. Their normalized limits must be equal, contradicting sigma!=0. This proves the full large-grid assertion. Every named point belongs to a prescribed triple, so the common circle contains all 4m-1 points.

## 5. Limits and next steps

The finite exceptional splitting theorem for m=5 remains valid; this larger theorem does not dispute it. The conclusion is a local theorem for a particular class of first-order projective line configurations, not a global exclusion of a large abstract grid in arbitrary point sets. It does not establish that a positive-density unit-circle system contains such an indexed grid, that its directions approach the required projective arrangement, or that the neighborhood size is uniform when the chart degenerates. Thus it cannot yet imply the unrestricted little-o statement. It does show that the second-order metric problem no longer blocks all sufficiently large *projective* grid stencils, even with arbitrary orientations: the open bridge is genuinely geometric/combinatorial extraction and scale control, or extending this method to other algebraic realizations of the stencil.

This is a new ordinary-mathematics result. The degree bound and radical argument are symbolic and not a finite sample or an appeal to genericity. No new full-target Lean proof, official checker verdict, or upstream acceptance is asserted.
