# Localization of near-full cycle-slope rank to logarithmically supported relations

Written mathematical milestone, not Lean or stock acceptance. Extends ShortRelationPacking.md and MultiplicitySlopeRigidity.md: the high rank is already forced by the span of *actual short cycles*, not just the full cycle matrix. No restriction on starts or the size of the occupied integer coordinates.

## 1. Finite statement

Take m distinct positive integer directions d_i<=n and one k-term integer progression for each, k>=2. Let A be their union, s=|A|. In the bipartite incidence graph the row vertices and site vertices are separate even if a row's starting integer equals a site. An edge from row i to its j-th site has label j e_i in Z^m, where e_i is the i-th standard basis vector and 0<=j<k.

A simple alternating cycle with at most ell row vertices gives an actual relation c in Z^m: at each row subtract the two indices with the signs induced by the cycle orientation. Thus support(c)<=ell, each nonzero coefficient has absolute value between 1 and k-1, and sum_i c_i d_i=0. Let W_ell be the rational span of these actual cycle vectors (not all arithmetically possible relations). Write r_ell=m-dim_Q W_ell.

Choose 0<epsilon<=1, 1<=L<=k, a prime p>=k, and an integer h>=1 with p^h>=2m. Put

    R = 1+ceil(log(mk)/log(1+epsilon)),
    ell=R+1,
    B_p = #{i:p|d_i},
    lambda=1+ceil(log(h+2)).

Then the finite estimate is

    r_ell <= epsilon*m*k/(k-L+1) + B_p
                 + (4*lambda*s/p) (1+p/L)^(h+1).             (1)

It is valid unchanged for rows in Z/qZ with arbitrary starts when q>ell*(k-1)*n (no primality condition on q). The terms of each row are distinct under this hypothesis. If q is smaller one must keep the cycle relations as congruences, so no claim about their rational integer kernel is made.

## 2. Cut a small fraction of the incidence edges

In any finite graph of E>0 edges, partition the vertices into connected induced pieces of radius at most R=1+ceil(log(E)/log(1+epsilon)), deleting at most epsilon E edges between pieces. Here radius refers to distance within the piece. To construct the pieces, choose a nonisolated vertex in the graph still remaining and grow its balls B_j. Let I_j count the internal edges and C_j the cut edges of B_j within the remaining graph. We have I_1>=1 and I_(j+1)>=I_j+C_j. If C_j>epsilon I_j for all 1<=j<=R then I_(R+1)>(1+epsilon)^R>=E, a contradiction. Take a ball with C_j<=epsilon I_j, remove its vertices, and repeat; handle isolated vertices singly. Every original edge is either internal to one piece or cut once, so total cut <=epsilon times total internal <=epsilon E. The BFS tree of each chosen ball has depth <=R.

Apply this to the incidence graph, E=mk. Fewer than or equal to epsilon mk/(k-L+1) row vertices have fewer than L surviving incident edges, because each such row lost at least k-L+1 edges. Call the other rows retained. A retained row belongs to one piece, with at least L of its original indices there. These need not be consecutive.

Integrate the signed vector edge labels along each piece's BFS tree, choosing its root to have vector zero. Every non-tree edge has a fundamental simple cycle of at most 2R+1 edges, hence at most R+1 row vertices. The discrepancy between the vector difference along that edge and its edge label is its signed cycle vector. All such vectors belong to W_ell. In the integer case dotting the discrepancy with d gives zero by telescoping actual coordinates, taking a row vertex's scalar coordinate to be its start. In the cyclic case the dot product is zero mod q and has absolute value <=ell*(k-1)*n<q, so is zero in Z.

Let W^Z be the integer span of these fundamental cycle vectors, W_p their F_p span, and V=F_p^m/W_p. Its dimension is at least m-dim_Q W_ell because reduction mod p cannot increase the rank of an integer matrix. The tree-integrated vectors reduced to V give a map of each piece's sites. If a retained row i has p not dividing d_i, its vector e_i in V is nonzero (dot with d mod p). Its L or more retained indices give L distinct points on an affine line because p>=k. All these lines in each piece lie in that piece's image of the occupied sites, whose cardinality is at most the actual number of sites in the piece. No equality of different pieces' root coordinates is required.

## 3. A partial-line multiplicity estimate

The full-line argument of MultiplicitySlopeRigidity.md extends as follows. For a set S in F_p^r (r>=2), suppose there are at least L distinct points on a line in each of theta p^(r-1) normalized directions (v,1), 0<theta<=1, 1<=L<=p. Then

    |S| >= (L theta p/(L+theta p))^r.                         (2)

For completeness, use the multiplicity grid inequality sum_x mult_x Q <= deg(Q) p^(a-1) for nonzero Q in a>=1 variables. It follows by induction on a: write Q(U,V)=sum_i c_i(U)V^i with highest nonzero coefficient c_b. At a fixed u apply a Hasse derivative in U of order mult_u c_b making the leading coefficient nonzero, then restrict to the V line. The resulting polynomial of degree b has total root multiplicity at most b; hence the sum of the original multiplicities over that fibre is at most p mult_u c_b+b. Sum and apply induction to c_b.

Put t=L/(L+theta p), a=theta p t, so a+L t=L. For an arbitrarily large integer N set D=ceil(a N)-1 and G=ceil(t N). If |S| binom(N+r-1,r)<binom(D+r,r), linear algebra supplies a nonzero polynomial F of degree <=D vanishing at each site with multiplicity >=N. For every Hasse derivative of order g<G, its degree is <=D-g, its site multiplicity >=N-g, and

    D+(L-1)g < aN+(L-1)tN=(L-t)N<LN.

Restriction to each listed line is therefore identically zero by the L roots with multiplicity. All derivatives of order <G of the leading homogeneous part of F vanish at the listed normalized directions (or are already zero if their order exceeds the degree). Dehomogenizing the leading part gives a nonzero polynomial in r-1 variables of degree <=D, with multiplicity >=G at each listed v. The grid bound contradicts G theta p^(r-1)>=aN p^(r-2)>D p^(r-2). Thus the dimension inequality is reversed; let N tend to infinity at fixed p,r,L to get (2).

For T>=1 normalized directions without a density assumption, take ceil((p^(r-1)/T) log(r+1)) independent uniform shears (y,z)->(y+wz,z). Some choice covers density theta=r/(r+1), by the expectation of uncovered directions. There are <=lambda p^(r-1)/T copies, lambda=1+ceil(log(r+1)). Applying (2) to their union and using

    L theta/(L+theta p) = L/(L+p+L/r),
    (1+ L/(r*(L+p)))^r <= exp(1/2)<2

gives

    |S| >= (p T/(2 lambda)) (L/(L+p))^r.                     (3)

Now allow any ambient dimension, provided all directions have nonzero value under a common linear functional f, and normalize by f=1. Project into F_p^(h+1), preserving f as the last coordinate, by a uniformly random linear map of ker f to F_p^h. Among T<=m distinct normalized directions the expected number of colliding unordered pairs is <=T(T-1)/(2p^h)<=T/4. Some projection retains at least T/2 distinct directions; the L line points remain distinct since f is preserved. Equation (3) gives

    |S| >= (p T/(4 lambda)) (L/(L+p))^(h+1).                 (4)

In dimension one the direction bound is immediate; the projection argument works also if ker f is zero.

## 4. Finish the rank estimate

For each piece let T_j count the distinct normalized vectors of its retained rows with p not dividing d_i. Apply (4) in V with f induced by dot with d. Summing over pieces gives sum_j T_j <= (4 lambda s/p)(1+p/L)^(h+1). The images of all m standard basis vectors generate V. The retained, nonexceptional ones span a space of dimension at most sum_j T_j; each discarded row or p-divisible direction adds at most one dimension. This gives (1). In particular the rank of the span of *all* integer relations of the stated support and coefficient bound is at least as large. The proof controls the stronger actual-cycle span.

## 5. Subpower and polynomial regimes

For every fixed A>sqrt(log 2), set k=ceil(exp(A sqrt(log n))) and suppose s<m/b for b>=1. Choose a fixed 0<delta<1/4 so log(2/(1-delta))<A^2, let L=ceil((1-delta)k), epsilon=delta/log n (for large n), and choose p in [k,(1+delta)k] by averaging. The prime number theorem gives >>_delta k/log k primes there for large k. Each d<=n is divisible by at most log n/log k of them, so one p has B_p <<_delta m log n/k. Take h=ceil(log(2n)/log p). The last term of (1), divided by m, is at most

    O(1/b) exp(-(A-log(2/(1-delta))/A-o(1))*sqrt(log n)),

since 1+p/L<=2/(1-delta), h=(1/A+o(1))sqrt(log n), and log lambda=o(sqrt(log n)). The first term is <=m/log n. Thus ell=O_delta((log n)^2) suffices for rank >=m(1-O_A(1/log n)). This conclusion is new for localized actual cycle relations even though the earlier unrestricted full-cycle rank bound has a smaller nullity loss.

More generally any epsilon with 0<epsilon<=1 can be used in (1) to trade relation support O(log(mk)/epsilon) against the first term. For fixed alpha>0 and n^alpha<=k<=n, choose L=ceil(k/2), epsilon=1/log n and p in [k,2k] by the same averaging. Here h is bounded in terms of alpha, and

    r_ell/m <<_alpha 1/log n + log n/k + 1/(bk)

for ell=O((log n)^2). The same assertion holds at arbitrary phases in any sufficiently large cyclic modulus under the explicit condition of Section 1. For any fixed desired error epsilon one can instead get support O_epsilon(log n). This gives many independent short relations, not just the earlier disjoint packing.

## 6. Consequence for prescribed coefficient boxes (local relation cutoff)

Let d_i=w dot v_i, v_i=(1,i_1,...,i_a) with 0<=i_j<B and M distinct positive directions, M<=B^a. Fix the length k, define R as in Section 2 with E=Mk, epsilon=1/3, and set S0=(R+1)(k-1). Suppose the Q-span of integer relations z annihilated by w with |z_0|<=S0 and |z_j|<=B S0 for j>=1 has dimension at most t. Then the previous coefficient-box matching exponents hold with this *local* cutoff instead of the global MB cutoff:

    k >= C_a B^(a/(a+1)) if t=0,
    k >= C_a B^t if t>=1.

Here the rank assumption is evaluated at the chosen length; longer rows can be truncated to that length. If k>=M Hall is immediate. Otherwise in any deficient subfamily use the same partition and tree integration, with edge vector j v_i. At least m/2 rows retain >=ceil(k/2) sites. The fundamental cycles are in the stated short-relation box; their common rational span has dimension <=t. For t=0, every v_i survives modulo any prime p in [k,2k]. For t>=1 choose a basis of actual cycle vectors and, for each v_i, a nonzero augmented minor of order rank+1. Such a minor exists since w dot v_i>0 and w kills the cycles. Its magnitude is <=(a+1)! (B S0)^a B <=B^O_a(1) when k<M<=B^a. At primes not dividing that minor, v_i survives in the quotient. As k>=B^t>=B, each minor has O_a(1) prime factors >=k. Choose a fixed number of primes in successive dyadic intervals starting at k by Bertrand's postulate. Some p, with k<=p<=C'_a k, preserves at least half the retained rows.

The affine projective-fibre argument of CoefficientBoxCycleCompression.md bounds the number of vectors per surviving projective direction by mu=B^t ceil(B/p)^(a-t): the inverse image of a one-dimensional quotient subspace has dimension <=t+1, and its intersection with first coordinate 1 has affine dimension <=t. Pivot on at most t of the remaining coordinates and count lifts. In each piece the partial-line polynomial estimate (3), choosing a functional nonzero on at least half its projective directions, gives >=c_a k times its number of surviving projective directions (p/k bounded, dimension <=a+1); dimension one is immediate. Summing piece sizes gives s>=c_a k m/(4 mu). If t=0 and k<=B, mu<=(2B/k)^a; if k>B, mu=1. If t>=1, p>=B so mu=B^t. Choosing C_a large forces s>=m in either case, contradiction.

The gain is that the relation cutoff is O_a(k B log(Mk)), not MB. In particular for M=B^a and t=0, choose k=ceil(C_a B^(a/(a+1))), T0=S0+1, T=B S0+1, and w=(1,T0,T0*T,...,T0*T^(a-1)). A short annihilating relation has z0=0 by reduction modulo T0, then z1=...=za=0 successively modulo T. The directions are positive and distinct. Their maximum n is comparable, for fixed a, to (k B log B)^a. Thus these explicit families have M=n^((a+1)/(2a+1)-o(1)), length k=n^(1/(2a+1)+o(1)), at arbitrary signed starts. This matches the scale of the earlier digit-box construction by a different local cycle argument; the local relation cutoff applies without a digit representation.

## Scope and next obstruction

This is a written theorem; the finite checker audits decomposition, actual cycle labels, quotient ranks and finite inequalities, not the infinite multiplicity proof or PNT. It does not rule out near-full rank for arbitrary directions and hence does not prove the unrestricted polynomial exponent improvement or solve the modular child. No historical priority or Lean/stock acceptance is claimed. The next useful obstruction would exclude near-full rank for these short supported actual relations, particularly for prime directions. The strong rank conclusion is about actual cycles of one chosen witness, not arbitrary independent formal relations.
