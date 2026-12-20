# A finite record criterion for sparse first-wrap agreements

Let H be the set of positive half-circumferences m for which the singleton line and the singleton ring of circumference 2m agree at time 2m. Write e_j for the first differing right-front coordinate at time 2^j. For r≥1 put P=2^r. Let o_r be the number of odd indices **in the list of physical sites** e_0,…,e_(r−1), equivalently the number of j<r with e_j odd. Put M_r={e_j/2 : j<r and e_j is even}. For d≥1 write b_r(d) for the maximum number of pairwise disjoint intervals of d successive integer sites contained in M_r.

For every interval I of P consecutive half-sizes with first element at least P/2+1, and every integer 1≤q≤P,

    |H∩I| ≤ min ( 2^(r−o_r),
                  ceil(P/q) + P Σ_(d=1)^(q−1) (1−2^(−d))^b_r(d) ).

The same pair calculation individually bounds the number of m∈I such that both m and m+d are in H by P(1−2^(−d))^b_r(d). All right-hand sides may be rounded down after the displayed operations.

Every e_j≤2·2^j because the advancing left front differs at that physical coordinate. Thus M_r is contained in [1,P/2]. Every period of P consecutive integer half-phases realizes the fair joint law of the distinct record bits in M_r. At time m+d, a B word 1 followed by d−1 zeros on one stipulated block is incompatible with agreement at both m+d and m: in d backward profile ticks it produces a black A at the site's eastern successor x+d. The two actual all-white obligations through their respective half-sizes cover this site, since x+d≤P/2+1. All the B words on disjoint blocks use distinct fair record bits, giving the claimed product bound. The odd-record halving of A gates gives the first entry of the minimum. This is a direct counting argument on integer phases and uses no assumption of statistical randomness of Rule 30.

For the second entry, divide I into subintervals of length q and one last, possibly shorter, subinterval. Allow one H-point per subinterval. If a subinterval contains more, pair each other H-point with its first H-point. Each pair has gap 1 through q−1, and distinct additional points produce distinct pairs of points in I. Summing the fixed-gap product bounds gives the second term. A sharper weighted formula using all translates on a full cyclic phase space is possible; the stated formula suffices for the actual integer intervals.

## Consequences

If M contains a run of L sites, then b_r(d)≥floor(L/d) once those records are available. For any q the upper Banach density of H is at most

    1/q + Σ_(d=1)^(q−1) (1−2^(−d))^floor(L/d).

To remove rounding, one may keep that finite run and let r increase. All sufficiently far dyadic-length blocks satisfy the estimate and arbitrary long integer intervals can be partitioned into blocks of that fixed length.

Choosing q≈log₂L−3log₂log₂L gives d*(H)≤(1+o(1))/log₂L as L grows. Indeed each term is at most exp(−2^(−q)floor(L/q)), and the exponent dominates a constant times (log L)^2. Arbitrarily long runs imply zero upper Banach density of H. This gives a finitary version of the Haar proof for the sparse child of the proposed canonical reduction.

There is also a rate for the individual gap d. If b_r(d)≥γr for all sufficiently large r, set η=γ log₂(1/(1−2^(−d)))>0. The number of pairs m,m+d in H in every sufficiently large dyadic interval [2^r,2^(r+1)) is at most 2^((1−η)r). Dyadic summation gives O_d,γ(N^(1−η)) pairs up to N when η<1; the endpoint η=1 gives O(log N). This concerns pairs at that fixed gap. The assumptions on the actual record sequence and the registered center-frequency problem remain open.

The applicable physical identities, including the exact phase offsets and the independent record-digit proof, appear in RECORD-RUN-DENSITY.md. The forbidden-word propagation has its own Lean source SectionEdge.lean and source-bound hosted gate.
