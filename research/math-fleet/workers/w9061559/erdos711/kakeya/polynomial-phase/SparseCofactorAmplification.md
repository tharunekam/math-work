# Sparse-cofactor amplification of component-local polynomial certificates

Research worker w9061559, 2026-12-09. Written implication of the existing sparse progression expansion manuscript, with an elementary alternative; not a new unrestricted bound or a Lean/stock verdict.

## 1. General setup and exact group lemma

Let distinct positive integer steps d<=n have arbitrary integer k-term rows R_d. Connect successive sites of each row. Every row is in a component C; choose u_C=min C. All sites in that component have coordinate t=x-u_C in [0,n(|C|-1)] subset [0,n^2 k]. Indeed consecutive sorted sites cannot have a gap >n in a connected component. No bound on absolute starts is required.

Assign each row a divisor q|d, a nonzero polynomial P (chosen from a list per component), and assume q|P(a_d-u_C) for its starting point a_d. Write b=d/q. Group by (C,P,q). In each group there are at most R distinct cofactors b (R<=n), their starts may be arbitrary, and they need not be genuine multiples after normalizing. Let r bound degrees. Let D>=1 bound at every site of a component the number of groups (P,q) with P(t)!=0 and q|P(t). The same D is allowed across all components. Remove from each group its own polynomial's integer zeros, at most r sites in total, not r per row.

For any subset of rows in one group, of size m, subtract a representative a of their common residue modulo q and divide by q: all rows have the common residue only if their original phases agree modulo q. **Without this agreement, partition into residue classes modulo q first.** Each residue class scales separately, and their original supports are disjoint. Distinct cofactors are preserved in each class. If every such scaled subfamily has union size >=(D+r)m, the unscaled group has the same bound after summing its residue classes. Removing the at most r roots reduces it to >=D m because m>=1. At every remaining site the group condition holds by congruence preservation, so at most D groups can claim it. Summing group bounds proves Hall for every arbitrary row subset and gives an SDR avoiding each row's own roots.

This exact lemma holds with group-specific quotas D+r and component-specific parameters. In particular, no claim that q|P(a_d-u_C) forces a common residue is made.

## 2. Sparse expansion amplification (conditional on earlier written (2))

Use the existing written inequality (2) in ../../unrestricted-upper/SparsePeriodSets.md (path: erdos711/unrestricted-upper/SparsePeriodSets.md). For m distinct steps <=n, arbitrary starts, k>=4 and union size s, it states

    m/s <= C exp(C Phi(n/m)) [sqrt(m)/k^(3/2) + m^(1/3)/k],

where Phi(t)=log(t)/log log(t) for t>=exp(exp(1)) and is extended constantly below that threshold. This is an analytic written input, not a stock or Lean theorem.

For every 1<=m<=R<=n, Phi(n/m)<=2[Phi(n/R)+Phi(R/m)] by monotonicity and the max-product bound. For every fixed c, exp(c Phi(v)) <= C_c v^(1/3) for v>=1 because Phi(v)=o(log v). Hence

    m/s <= C' exp(C' Phi(n/R)) [sqrt(R)/k^(3/2) + R^(1/3)/k].

For the sqrt term, (R/m)^(1/3) sqrt(m)<=sqrt(R); for the cube-root term the factors cancel. Choosing a sufficiently large absolute C'' gives s>=(D+r)m whenever

    k >= max(4, C'' (D+r) R^(1/3) exp(C'' Phi(n/R))).             (A)

Indeed both terms are <=1/[2(D+r)] with the constants absorbed. Apply this to each residue class and every row subset as in section 1. This improves the direct component-local certificate length proportional to R from PolynomialPhaseCertificates.md, and the elementary square-root cofactor length, using the established written sparse expansion as a dependency.

If k is proposed polynomial in n, degree is fixed, and coefficient heights are n^O(1), then at nonzero values |P(t)|<=n^O(1), so tau(|P(t)|)=n^o(1). For a fixed number of polynomial labels per component, D=n^o(1). If R<=n^gamma, for any fixed epsilon>0 the proposed k=ceil(n^(gamma/3+epsilon)) suffices for large n. This applies to arbitrary independent signed starts with the stated component certificates, not all phases. The component diameter argument also applies when the polynomial labels and factors are selected after the entire family is given.

## 3. Elementary alternative without the sparse analytic input

In one residue class and one group, rows of distinct cofactors b,b' meet in at most 1+(k-1)gcd(b,b')/max(b,b') sites by lcm spacing. If T is an upper bound for max_b sum_{b'!=b} gcd(b,b')/max(b,b') over the allowed cofactor set, the union s of m<=R rows satisfies

    s >= m k^2/[k+R-1+(k-1)T]

by Cauchy-Schwarz. Thus k>=max(1,ceil(sqrt(2(D+r)R)),ceil(2(D+r)(1+T))) suffices for s>=(D+r)m. T<=max_{b<=n}tau(b)(2+ceil(log_2 n)) by bounding gcd with the sum of its divisors and summing over multiples below and above b. This gives the independent exponent gamma/2+epsilon in the same certificate regime. Root removal and residue splitting are exactly as in section 1.

## 4. Sparse exceptional primes, unrestricted directions but restricted offsets

Let B be a set of exceptional primes and S_B(n) the integers <=n supported entirely on B, including 1. Put R=|S_B(n)|. Let L_good be the factor of lcm(1,...,n) supported outside B. If a nonzero fixed-degree polynomial P of polynomial height obeys P(-M)=0 mod L_good, write each d=q*b with b its B-supported part. In the local coordinates x-M of (M,M+nk], each chosen genuine multiple row satisfies q|P(x-M). We may use the common origin M rather than u_C, since the entire window has polynomial width. Hence D=n^o(1), and (A) gives

    width O_epsilon(n^(1+gamma/3+epsilon))  if R<=n^gamma.

This is a conditional improvement over the previous elementary width exponent 1+gamma/2+epsilon. The elementary alternative in section 3 proves that earlier exponent independently. If every exceptional prime exceeds sqrt(n), then R=1+|B|. If |B|<=n^delta for fixed 0<=delta<1, the conditional restricted exponent 1+delta/3+epsilon is strictly below 4/3 for sufficiently small epsilon. Phases modulo exceptional prime powers are entirely arbitrary; good phases must satisfy the polynomial congruence. When R=n^o(1), both proofs give near-linear matching.

## 5. Limits and verification

The exact group lemma and elementary alternative are written elementary proofs. The cube-root conclusion is explicitly conditional on the existing written sparse expansion inequality. A finite audit checks residue splitting, congruence preservation, group quota certificates, root deletion, overlap charging and final matchings; it cannot establish the analytic input. No historical novelty, universal polynomial-exponent saving, official checker acceptance, or solution to the modular child is asserted. No changes to shared ownership or upstream submissions follow from this result.
