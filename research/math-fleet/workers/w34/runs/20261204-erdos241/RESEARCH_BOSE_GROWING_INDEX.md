# A sublogarithmic integer folding and logarithmic modular folding

Worker w34, Erdos 241. Use the ordered splitting ensemble for the cubic Bose--Chowla construction, with q a prime power, L=q^3-1, d dividing L, and M=L/d. Its generic product-cover argument is in bc0e3a8a86a34d7e90abc0db20291686b4fef465 (odd characteristic) and f3318330f2c73344070af3757aba3af0b861ca83 (characteristic two). Fix a generator of the multiplicative group and a degree-three element theta; the projected integer for label x is the least residue a(x)=log(theta-x) mod M, with normalized height a(x)/M in [0,1). Choose one label representing each element of the retained set, so that the map is injective on the chosen labels. The constants below are uniform over theta and the generator. Logarithms of sizes are natural unless indicated otherwise.

* For every fixed epsilon>0, modular B3 thinnings satisfy d(|a(U)|/q)^3<=1+o(1) when d<=(1/(4 log 6)-epsilon) log q.
* If d=o(log q), put w=N/M for an interval of N consecutive canonical integer sites. The interval may shrink in relative width. Uniformly whenever (2d+1) log(1/w) <= (1/4-epsilon) log q, an integer B3 thinning satisfies d[|a(U) in that interval|/(q w)]^3 <= 1+o(1). In particular its cubed cardinality divided by N is at most (1+o(1))w^2. No assumed positive density of retained labels is needed.

Both statements concern only this cubic construction. The work is written mathematics; these growing-index statements have no Lean receipt.

## Dependence of the finite character estimates on the index

In the good-parameter argument there are k=2(d-1) splitting fields over the geometric z-line, with group S_3 in each factor. For the paired tuples of source labels (r,s,s') the number of exceptions is at most C d^2 q^2 with an absolute constant C. Indeed each generic proper pencil, nonvanishing coefficient, nondegeneracy above z=theta and degree-drop check has constant degree. For a private branch at each of the k cubics, the remaining-object product that appears in the univariate divisibility condition has z-degree O(d) and parameter degree O(d), because the degrees of the individual branch polynomials are absolute. This remains true after the fixed fourth power in odd characteristic, or after multiplying by the single triple-root polynomial in characteristic two. Pseudo-division by a polynomial of constant degree and constant parameter degree needs O(d) steps, each increasing parameter degree by at most O(1). At least one resulting remainder coefficient per target factor is nonzero by the generic branch proof in the corresponding characteristic. Exclude its zero set. Summing over the O(d) tests gives the count stated above.

The good product fields are linearly disjoint. Their compositum has degree D=6^k, and its smooth geometric curve has genus O(dD), including in wild characteristic. To see the sharper dependence, each single factor's ordered-root curve has projective degree at most 6: impose its first monic cubic root and the remaining divided monic quadratic for its second root; these have total degrees at most 3 and 2 in the two root variables and z. Thus a plane projection or the standard degree-genus bound gives genus at most 10 per single splitting field. For any discrete valuation ring R on the geometric projective z-line, let O_i denote its integral closure in the i-th field. These are free rank-six R-modules. The tensor product of the orders embeds into the compositum as a full-rank suborder of the maximal order, by linear disjointness and freeness. Its trace-pairing determinant is the product of the O_i discriminants to the D/6 power (Kronecker product of the trace forms). The discriminant of the maximal order divides this one by the square-of-index formula over the DVR. Summing local valuations at all points, including infinity, and applying Riemann--Hurwitz with the full different yields

    deg Disc(compositum) <= (D/6) sum_i (2 genus_i - 2 + 12) <= 5 k D.

The bound follows; no tame-branch assumption is needed here. There are O(d) branch values on the z-line and O(dD) points above them. Zero or pole divisors of a root argument have O(D) points per coordinate: each root is integral off infinity and equals a conjugate of theta only above the corresponding z=theta conjugate when r,s are in k. Hence the tame rank-one sheaf in the paired sum has O(dD) punctures. Its complete trace is O(dD sqrt(q)) by the geometric nontriviality in the private-sheet argument. The analogous unweighted point count has error O(dD sqrt(q)). In comparing counts, discarded z-fibers have total O(dD) ordered weight. The same estimates apply to either projected single sublist.

Consequently the three arbitrary input-mark tests and arbitrary multiplicative-character tuple in the two free slots of every other row have normalized error at most

    E_d <= C (sqrt(d) 6^(d-1) q^(-1/4) + d 6^(d-1) q^(-1/2)).          (1)

Normalization is q^(-3), independently of the number of configurations. Indeed the good paired inner products after division by q are O(dD/sqrt(q)). For the O(d^2/q) exceptional fraction, individual kernels are at most 6^(d-1) (plus one for centering), so each paired mean is O(D). Take the square root after Cauchy--Schwarz. Constants are absolute, and d=1 is the elementary unfactored case. For the zero character tuple the main term is the product of the three empirical weight means; for any other tuple it is zero. Character nontriviality here means nonprincipal on the finite multiplicative group; integer Fourier indices are taken modulo the relevant height grid period.

Normalized ensemble mass is 1+O(E_d); for an input row with three retained labels it is alpha^3+O(E_d), alpha=|a(U)|/q. The same holds with any row as input. A modular B3 thinning forbids two distinct retained rows. Thus d alpha^3<=1+O((d+1)E_d), giving the claimed modular range.

## Gaussian windows on the circle

Consider now a sequence with d=o(log q). Let J be any ordinary interval of canonical heights with width w=N/M satisfying the stated condition, and let mu be the empirical submeasure on J of retained heights with weights 1/q. Write alpha=mu(R). We retain q-dependence of mu and alpha throughout.

Take any positive h sufficiently small; it will be chosen relative to w below. Put G_h(x)=exp(-x^2/(2h^2)), W_t(x)=sum_(n in Z) G_h(x-t+n), and B=2 pi h^2/sqrt(3). The circle triple convolution of W_t is

    K_t(S)=B Theta_h(S-3t),
    Theta_h(v)=sum_n exp(-(v+n)^2/(6h^2)).

With Haar probability as circle integration, the Fourier coefficients of the periodized Gaussian at t=0 are nonnegative. Thus W_t has absolutely summable coefficients of sum of moduli W_0(0), independently of t. For all small h, this sum and every window supremum are bounded by 2, since W_0(0) tends to 1.

Weight every row of an actual configuration by the three factors W_t at its three canonical heights. Call a row eligible when all three labels are retained in J and all their ordinary representatives lie in [t-a,t+a], where 0<a<1/6. For that t at most one row is eligible: their sums would differ by an integer of magnitude at most 6a<1 after normalization, hence agree exactly, contradicting integer B3 since the complete ordered-row multisets are different. Equivalently the unordered multisets represented by different rows are distinct, while the labels within a row may repeat. Unmarked rows need not have the same real carry.

For each t the uncolored weighted count (normalized by q^3) is

    D_h = B^d integral_(-1/2)^(1/2) Theta_h(v)^d dv

up to an additive error at most q^(-1/4) exp(O(d)) + d exp(O(d))/(Mh), uniformly in t and small h. With a designated row eligible, its count has the same error relative to the main *formula* (the error is additive): integrate three source factors W_t(x_i) 1_{|x_i-t|<=a} against mu^3 and multiply the integrand by K_t(sum x_i)^(d-1). We justify using continuous response convolution despite the finite height grid. Expand the three window factors on each response row into an absolutely convergent Fourier series; its forced last coordinate allows its mode to be absorbed into the source product and the other two free slots. Formula (1) costs at most E_d times the product Wiener norms and source suprema, hence q^(-1/4)exp(O(d)). The zero-mode contribution is the integral over independent UNIFORM GRID points in the two free slots of every response. Replacing each two-dimensional grid sum of a smooth bounded integrand by its torus integral costs O(1/(Mh)) uniformly in S,t since each window has derivative bounded by C/h. Telescoping d-1 powers costs at most d exp(O(d))/(Mh). In the uncolored calculation the three source empirical heights can also be replaced by uniform grid points: in the Fourier expansions each nonprincipal grid character has mean at most 2/sqrt(q) by Katz's cubic line estimate, and the product Wiener norms are exp(O(d)). Replacing the resulting source grid by Haar costs d exp(O(d))/(Mh), again by the derivative bound. This proves the claimed additive accuracy. A bounded product of arbitrarily discontinuous membership marks on the source requires no approximation.

We use the exact lower bound

    Theta_h(v)>=Theta_h(0) exp(-v^2/(6h^2))     for all real v,          (2)

obtained by pairing the positive and negative summands in n and using cosh>=1. The corresponding upper bound for the peak integral is uniform even when d stays bounded or tends to infinity with h. On |v|<=1/4 pair the nonzero n terms of the two signs. Using cosh(x)-1<=x^2 exp(|x|)/2 gives

    Theta_h(v)/Theta_h(0)
      <= exp(-v^2/(6h^2)) [1+C v^2 h^(-4) exp(-1/(12h^2))].

Indeed the sum of n^2 exp(-(n^2-2n|v|)/(6h^2)) for n>=1 is O(exp(-1/(12h^2))). Consequently on this interval the ratio is at most exp(-(1-e_h)v^2/(6h^2)) where e_h=C h^(-2)exp(-1/(12h^2)). On the complement in a period one has Theta_h(v)<=C exp(-1/(96h^2)). Its d-th power is o_h(h/sqrt(d)) uniformly for d>=1. Gaussian integration on the first interval, and Theta_h(0)>=1, now show that

    D_h <= (B Theta_h(0))^d sqrt(6 pi) h / sqrt(d) [1+o_h(1)].          (3)

Here o_h(1) tends to zero as h decreases independently of d.

## Center averaging without a continuity hypothesis on the retained labels

Integrate the eligible versus unmarked inequality over all centers in J enlarged on each end by a. Its length is w+2a, including when a center is outside [0,1]. Lower bound each eligible source window by its real Gaussian and each response convolution by (2). For x_1,x_2,x_3 in J and bar x their mean, the resulting product excluding its fixed (B Theta_h(0))^(d-1) factor is

    exp(-sum_i(x_i-bar x)^2/(2h^2)) exp(-3d(t-bar x)^2/(2h^2)).

With no eligibility cutoff the integral of this expression over the full real t-line is exactly d^(-1/2) integral_R product_i G_h(x_i-t) dt. Truncating by all |x_i-t|<=a forces t inside the specified enlarged J and loses at most

    C h d^(-1/2) exp(-a^2/(16h^2))

per input triple. Indeed if some |x_i-bar x|>a/2 the first exponential is at most exp(-a^2/(8h^2)); otherwise a failing cutoff forces |t-bar x|>a/2 and the Gaussian tail gives the estimate. Integrating the lost amount against mu^3 supplies the factor alpha^3.

Write F(t)=integral G_h(x-t) dmu(x). On J enlarged by a the integral of F is at least alpha sqrt(2 pi)h[1-C exp(-a^2/(4h^2))]. Jensen there gives

    integral_R F(t)^3 dt >= alpha^3 (sqrt(2 pi) h)^3
           [1-C exp(-a^2/(4h^2))]^3/(w+2a)^2.

Combining this lower bound and the cutoff loss, the designated eligible count integrated in t is at least

    (B Theta_h(0))^(d-1) / sqrt(d) * alpha^3 * (sqrt(2 pi)h)^3
     * [ (1-C exp(-a^2/(4h^2)))^3/(w+2a)^2 - C h^(-2) exp(-a^2/(16h^2)) ]

apart from the uniform additive mixing errors. By row symmetry, multiply by d and bound by (w+2a)D_h plus the errors. Since

    (sqrt(2 pi) h)^3 = B sqrt(6 pi) h,

the comparison takes the following relative form once d times the absolute mixing error is o(B^d h/sqrt(d)):

    d alpha^3 <= (w+2a)^3 Theta_h(0) [1+o_h(1)+o_q(1)] /
      [(1-C exp(-a^2/(4h^2)))^3 - C (w+2a)^2 h^(-2) exp(-a^2/(16h^2))].

The integrated error has a factor w+2a, since integration is over that interval. This is essential for the shrinking-window range. In particular this estimate compares absolute counts without dividing by an unknown retained density.

Choose delta=exp(-sqrt(log(q)/(1+d))), h=w delta, and a=h sqrt(80 log(1/delta)). Then delta tends to zero, a/w tends to zero and 6a<1 eventually, uniformly along d=o(log q). We have

    (2d+1)log(1/h) <= (1/4-epsilon)log q + O(sqrt((1+d)log q))
                       <= (1/4-epsilon/2)log q

eventually. Since 1/M=d/(q^3-1) and 1/h<=q^(1/4), the Riemann error is absorbed in q^(-1/4)exp(O(d)). Thus d times the total absolute error really is o(B^d h/sqrt(d)), since B^d h = (2 pi/sqrt(3))^d h^(2d+1). The bracket in the denominator tends to one: (w+2a)^2 h^(-2)exp(-a^2/(16h^2))=O(delta^3). Also Theta_h(0) tends to one. This proves d(alpha/w)^3<=1+o(1), including for shrinking w. Finally q^3/M=d(1+o(1)) converts the bound into the asserted cubed-cardinality estimate.

The proof uses no rate of Lebesgue differentiation or density regularity of the chosen labels. The exponentially costly simultaneous splitting estimate is why the growing-index and shrinking-window conditions are retained.
