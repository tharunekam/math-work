# Stronger countermodel: recursive monochromatic clique-census upper bound

This is a further refinement of CoupledMoment.md, for the same oscillatory W. It addresses the natural objection that the trivial binomial bound ignores the graph-theoretic fact that successive monochromatic clique extensions have smaller Ramsey neighborhoods.

## Actual graph inequality, and numerical replacement

For a (k,k)-avoiding red-blue complete graph of N vertices, let C_s be the total number of monochromatic s-sets. For s>=2,

    C_s <= min(choose(N,s), floor((2/s!) prod_{i=0}^{s-1} (R(k-i,k)-1)))

when N=R(k,k)-1. Indeed, count ordered red s-cliques. There are N choices for the first vertex; once i vertices form a red clique, their common red neighborhood has at most R(k-i,k)-1 vertices. Multiply these bounds and divide by s!, since each clique gives exactly s! ordered tuples. Apply the same argument to blue and add. The binomial bound follows from disjointness of red and blue s-sets. This is a written deduction from the previously verified Ramsey common-neighborhood bound; it is not a new kernel-checked graph theorem.

For the countermodel, define n=k-1, N=W(n,n), A=W(s-1,n), B=W(max(0,n-s),n), and the integer numerical census ceiling

    T_s=min(choose(N,s), floor((2/s!) prod_{i=0}^{s-1} W(n-i,n))).

The claim is that the SAME W satisfies, for every sufficiently large n and simultaneously all 2<=s<=n+1 and q>=0,

    N (N-1)^q <= 2^max(q-1,0) [2 A N^q + T_s B^q].         (1)

Unlike CoupledMoment.md, this is not only the binomial relaxation: it incorporates the entire recursive off-diagonal clique-extension ceiling. The proof does not assert the existence of an actual graph with census T_s.

## Uniform census estimates

Use c=7/4, D=M-1, L=log N, and eta=log c/log 2. The envelopes established for W give

    L=Theta(n), L>=(2/3)n log c-O_M(1),
    log W(n-i,n)>=L-i log c-O_M(log n) for 0<=i<=n-1.

For the latter, use W(n-i,n)>=c^g(n-i)/2 and N<=n^(2D)c^g(n), together with the unit increment bound on g. Also log A >= (2/3)s log c-O_M(1) for all 2<=s<=n+1, by W(s-1,n)>=c^g(s-1)/2.

For 2<=s<=n, let P_s=(2/s!) prod_{i=0}^{s-1} W(n-i,n). Summing the preceding log bound, and using log(s!)<=s log s, gives

    log P_s >= sL - (s(s-1)/2) log c - O_M(s log n).         (2)

The same lower bound holds for choose(N,s), by choose(N,s)>=(N/s)^s. Both quantities exceed 2N uniformly for large n: for s>=sqrt(n), (2) is at least (log c)sn/6-O_M(s log n), which grows faster than L; for s<sqrt(n), use the sharper estimate below. Rounding P_s down loses at most log 2 when P_s>=2, so (2) holds for log T_s, with an adjusted constant.

For 2<=s<=sqrt(n), the uniform W(x,y)<=1.95 W(x-1,y) from Combined.md is applicable to every i<=s. Put d=1.95. Multiplying W(n-i,n)>=N d^(-i), we obtain the sharper bound

    log T_s >= sL - (s(s-1)/2) log d - s log s - O(1).      (3)

For clarity, this also establishes that P_s and choose(N,s) exceed 2N before any rounding: s^2+s log s=o(sL) uniformly in this range, and s>=2. Thus T_s>2N for all 2<=s<=n and n large.

## Proof of (1)

For q=0 the result follows from T_s>2N, or A=N if s=n+1. For q>=1, it suffices to prove N<=2^q A+(T_s/2)(2B/N)^q. The s=n+1 case has A=N. The s=n case has B=0 and A>=N/1.95 by the uniform unit ratio, so 2^q A>=N. Otherwise s<=n-1 and B>0.

Assume the first term fails, so q log 2 < L-log A. If s<=sqrt(n), then log(N/B)<=s log d and q<L/log 2. Using (3) and the negative coefficient log 2-s log d, the log of the second term is at least

    L + s(1-log d/log 2)L - (s(s-1)/2)log d - s log s-O(1).

The positive extra term dominates uniformly since s<=sqrt(n), L=Theta(n) and d<2. Thus this term exceeds N.

If sqrt(n)<s<=n-1, then log(N/B)<=s log c+O_M(log n). Also q <= [L-(2/3)s log c+O_M(1)]/log 2, using the lower bound on A. As log(N/B)>=0 by monotonicity, multiplying the nonnegative upper bounds gives

    q log(N/B) <= eta sL -(2/3)eta s^2 log c + O_M(n log n).

Combining this with (2) and dropping the favorable q log 2 term gives

    log[(T_s/2)(2B/N)^q]
      >= s(1-eta)L + ((2/3)eta-1/2) s^2 log c - O_M(n log n).

Here eta<1 and eta>3/4, the latter since (7/4)^4>2^3. Both leading coefficients are positive. Since s>sqrt(n), the first term is Omega(n^(3/2)); it dominates the O_M(n log n) error and L=O(n). Hence the second term again exceeds N. This exhausts every integer s,q and proves (1).

## Implication and limitation

The countermodel preserves exact prescribed Ramsey strips, both additive composition inequalities, the full shifted product composition inequality, exact Pascal, near-diagonal decrements, AND, asymptotically uniformly, the coupled moment inequality even after replacing its clique count by the minimum of the binomial and recursive clique-extension ceilings. Its diagonal roots still oscillate between (7/4)^(2/3) and (7/4)^(5/6).

The obstruction is stronger than a test of separate leading entropy profiles: it is a single discrete array obeying all those conditions. It does not prove that T_s can be realized as the census of any graph, does not address mixed red-blue pinning or degree covariance, and does not establish the corresponding inequalities on the genuine-Ramsey-strip finite prefix. An actual Ramsey convergence argument must use something more restrictive than these particular numerical relaxations. The exact proof of root convergence and its value remain open.

The companion check_recursive_census.py uses the binomial surrogate and exact integers, checks all q below the rigorous first-term cutoff, and records the finite results. The mathematical argument above is written, not yet formalized.
