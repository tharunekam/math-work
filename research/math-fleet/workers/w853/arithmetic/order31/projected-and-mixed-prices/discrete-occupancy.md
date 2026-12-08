# A discrete Taylor lower bound for a multiplicative occupancy tilt

Fix a real number Y>1. Put a=Y−1 and r=1−1/Y. For any two nonnegative integer occupancies i,j,
$$
Y^{i-j}\ge 1+ai-rj+ar\binom{i}{2}-arij+r^2\binom{j}{2}-r^3\binom{j}{3}.
$$
Quantities on the right have degree at most two, apart from one univariate falling-factorial moment. This inequality is pointwise, so it holds after averaging under any finite reference law.

To prove it, first expand (1−r)^j through its degree-three Taylor polynomial at zero. For j≥4, Taylor's integral remainder is nonnegative since the fourth derivative is nonnegative on [0,r]. For j≤3 expansion is exact. Next observe Y^v≥1+rv at every integer v: the line joins the two values at −1 and 0, and strict convexity bounds that secant from above only in the open interval between its nodes, which contains no integer. Sum this inequality from v=−j through i−j−1, use the exact identity Y^{i−j}=Y^{−j}+aΣY^v, and simplify. Empty sums have value zero. Equality in the secant step holds precisely when that integer interval is contained in {−1,0}. Equality in the first step holds precisely when j≤3.

For higher-order controls, let k≥1 and choose any 2k consecutive integer nodes m,m+1,…,m+2k−1. Let P be the real polynomial of degree ≤2k−1 interpolating Y^v on those nodes. Then P(v)≤Y^v at every integer v. Indeed, the interpolation remainder away from the nodes is a positive divided difference of order 2k multiplied by the product of the distances from the nodes. The product is nonnegative on the integer lattice: outside the nodes all factors have one common sign, and there are an even number of factors. For the positivity of the divided difference use the Rolle-theorem remainder for the exponential including its strictly positive 2k-th derivative. Thus if Q(v+1)−Q(v)=P(v), which determines a polynomial of degree at most 2k up to a constant, then
$$
Y^{i-j}\ge \sum_{l=0}^{2k+1}(-r)^l\binom{j}{l}+a[Q(i-j)-Q(-j)].
$$
Taylor's integral remainder again gives the one-variable term. Taking expectations requires joint moments only up through degree 2k, and a single extra pure moment of j of order 2k+1. If Y is rational then the polynomials have rational coefficients. For k=1 use m=−1 to recover the first inequality.

At order 31 the swap of lags four and five gives Y=5/4, i=N_4,j=N_5 under the natural permanent law. Multiplying by 3000 gives coefficients 3000,750,−600,75,−150,60,−4 in the basis 1,i,j,(i)_2,ij,(j)_2,(j)_3. The original univariate third moment and the original first and second data are given in the linked predecessor packets. This comparison applies to that complete single permutation; mixed or arbitrary ratio words need their own lower estimates.

## Optimizing the nodes from the known reference moments

The consecutive-node condition may be relaxed. Any 2k distinct integer nodes arranged as k pairs of adjacent integers suffice: each quadratic (v−m)(v−m−1) is nonnegative on integer v, so the product of all these quadratics is nonnegative. The same interpolation remainder proof works for the negative-exponent sequence Y^(−j): all its even real derivatives are positive. In particular a cubic interpolant of Y^(−j) at any two disjoint pairs of consecutive nonnegative occupancies yields a valid lower estimate involving only the first three moments of j. The Taylor/Bonferroni cubic above is the interpolant at 0,1,2,3. One may maximize the bounds from finitely many pairs using those same available moments. Rational Y gives a rational calculation with no logarithms.

For the summed term the *best affine lower bound* from the first two joint moments has an explicit correction. Assume E i>0 and let z=[E binom(i,2)−E(ij)]/E i and m=floor z. On each outcome list the integers v from −j to i−j−1 inclusive, then average these lists with their multiplicity. This gives a probability distribution on integers of mean z by the telescoping identity for Σv. The affine line joining Y^m and Y^(m+1) is a global lattice minorant; it gives the lower contribution a·E i·[(m+1−z)Y^m+(z−m)Y^(m+1)]. Its value is optimal among all affine functions bounded by Y^v at integer v, since evaluation at z is a convex combination at these two nodes. If E i=0 then i=0 almost surely and this contribution vanishes. The fixed nodes −1,0 are one admissible choice. The optimization uses no further moments and can be independently combined with the choice of cubic for the pure j term.

More broadly, for a signed change in several lag prices whose logarithmic ratios are integer multiples of the same log Y, take i and j to be the respective integer-weighted sums of occupancies. The same inequalities apply term by term. Application still requires the third pure moment of the entire weighted negative sum j, which in general contains mixed third moments of the affected negative lags.
