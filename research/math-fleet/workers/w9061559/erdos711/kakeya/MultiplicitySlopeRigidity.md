# Multiplicity directional bound and subpower universal slope rigidity

2026-12-08. Written mathematical extension of UniversalSlopeRank.md. Uses the standard polynomial multiplicity method, proved below in the needed form. New application is the cycle-slope obstruction at subpolynomial row length, not a claim of novelty for finite-field Kakeya bounds. No Lean/stock verdict.

## 1. Multiplicity grid bound

For a nonzero polynomial Q in h variables over F_p of total degree e, define mult_z Q as the minimum total degree of a nonzero monomial in Q(z+T). Then

    sum_(z in F_p^h) mult_z Q <= e p^(h-1).

For h=1 this is the sum of root multiplicities. Inductively write Q(U,V)=sum_(i=0)^s c_i(U)V^i with c_s nonzero. At u choose a Hasse derivative in U of order beta=mult_u c_s which makes the leading coefficient nonzero. Its evaluation at u is a nonzero univariate polynomial of degree s in V. Taking a Hasse derivative of total order beta lowers multiplicity by at most beta (from the translated Taylor coefficients); restricting the remaining variables to a line cannot decrease multiplicity. Consequently for each u the sum of mult_(u,v) Q over v is at most p beta+s. Sum over u and use induction, since deg c_s<=e-s. This works in every characteristic, including p<=e.

## 2. Density-sensitive full-line lower bound without factorial loss

Let r=h+1>=2, and let S in F_p^r contain full affine lines in normalized directions (v,1), v in W subset F_p^h, with |W|>=theta p^h, 0<theta<=1. Then

    |S| >= (p theta/(1+theta))^r.                      (A)

Put a=theta/(1+theta). For arbitrary large integer N, let D=ceil(a N p)-1 and L=ceil((1-a)N). If |S| binom(N+r-1,r)<binom(D+r,r), linear algebra supplies a nonzero polynomial F of total degree at most D vanishing with multiplicity at least N at every site. The equations are all Hasse derivatives of order <N. Let e be the actual degree and F_e the nonzero leading homogeneous part.

For any multi-index gamma of order g<L, the Hasse derivative F^(gamma) has degree <=D-g. At every point of S its multiplicity is at least N-g. Restricting to each full line, its univariate restriction has p roots counted with multiplicity at least p(N-g); since

    D+(p-1)g < a N p+(p-1)(1-a)N < Np,

the restriction is identically zero. In particular F_e^(gamma)(v,1)=0 for each listed direction: it is the degree-(e-g) coefficient of the restriction when e>=g, and is already zero when e<g. The dehomogenization G(v)=F_e(v,1) is a nonzero polynomial of degree <=e, since homogeneity gives a distinct top-coordinate exponent for each monomial in v. Its Hasse derivatives of order <L vanish at every v in W (use gamma with final coordinate zero). Thus the grid bound gives

    L theta p^h <= sum_v mult_v G <= D p^(h-1),

whereas the left side is >= (1-a)N theta p^h = a N p^h > D p^(h-1). Contradiction. Hence |S|>=binom(D+r,r)/binom(N+r-1,r) for all sufficiently large N. Taking N to infinity with p,r fixed yields (A). No factorial loss remains.

## 3. Arbitrary number of directions

If |W|=M>=1, apply independent shears (y,z)->(y+wz,z) with uniform w in F_p^h. For r=h+1 put lambda=1+ceil(log(r+1)), and take T=ceil((p^h/M)log(r+1)) copies. The expected number of uncovered normalized directions is <=p^h/(r+1), so some choice covers density >=theta=r/(r+1). Since T<=lambda p^h/M and |union|<=T|S|, (A) gives

    |S| >= [p M/lambda] (r/(2r+1))^r
         >= p M/(2^(r+1) lambda),                    (B)

using (1+1/(2r))^r<=exp(1/2)<2.

Return to the quotient of actual integer sites by row second differences defined in UniversalSlopeRank.md. Let p<=k, let u count directions prime to p, and t count their distinct normalized vectors. Choose h>=1 with p^h>=2t. The projection proof there yields an image of at most s occupied sites containing full affine lines in at least 3t/4 distinct normalized directions. Substituting M>=3t/4 into (B) yields

    s >= p t / C_h,   C_h=3 * 2^(h+1) * (1+ceil(log(h+2))).   (C)

The same exact relation certificates still hold. In particular for every Hall-deficient family (s<m), for any h>=1 with p^h>=2m,

    dim_Q ker C_matrix <= m-u+t < m-u+C_h m/p

when u>0, and the number of unit directions whose normalized vectors collide is constrained as in UniversalSlopeRank.md. This improves the factorial constants there to exponential times logarithmic constants. It applies even to arbitrarily large signed starts and does not impose a digit representation.

## 4. Consequence at subpolynomial row length

Take any fixed A>sqrt(log 2). Let n grow, with

    k = ceil(exp(A sqrt(log n))) <= n,

and assume there is a Hall-deficient integer family with m<=n directions, each of length k. There are >=c k/log k primes in [k/2,k] for large k by PNT. Each d<=n has at most log n/log(k/2) distinct prime factors in that interval. Thus some such prime p has m-u <= O(m log n/k); for large n this is <m/2. Choose h=ceil(log(2n)/log p). Then

    h = (1/A + o(1)) sqrt(log n),
    log C_h = ((log 2)/A + o(1)) sqrt(log n),
    log p = (A + o(1)) sqrt(log n).

Consequently every such deficient configuration satisfies

    dim_Q ker C_matrix
      <= m exp(-(A - (log 2)/A - o(1)) sqrt(log n)).          (D)

The loss from the nonunit directions is smaller on this scale, because log(log n)=o(sqrt(log n)). For rows of prime direction >k the nonunit term is identically zero. The conclusion also applies to cyclic configurations satisfying the exact empty-gap lifting hypothesis. In particular at subpower length n^o(1), the slope space of a deficient family must be exponentially small relative to its row count in sqrt(log n). A family with a uniform lower bound on slope nullity for all Hall subfamilies that exceeds the right side admits SDR.

This is a necessary structural condition, not a proof that the slope space has large dimension. The cycle matrix may have rational nullity one, even though its integer slope vector is nonzero and the row directions are all distinct. There is no unrestricted matching-width improvement or prize claim. An actual theorem preventing near-total cycle rigidity for all deficient families, or a contradiction from the two-coordinate certificates, is still missing.

## 5. Audit scope

The companion exact finite checker checks Hasse multiplicity sums and derivative identities in small fields, finite dimension inequalities at the selected parameters, and an explicit full-line union family. It does not replace the general polynomial proof or constitute a Lean verdict.
