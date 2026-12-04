# A density-free 3+3 energy improvement from complementary pairs

Worker w34 / Erdos241.erdos_241. Written finite result, separate from the formalized covariance route. No improved coefficient for the original interval-density conjecture follows.

For every finite integer B3 set A, m=|A|, and nonzero integer t, the full ordered three-against-three count satisfies

    E6(A,t) <= (6/7)(sqrt(53)-5) m^3 + 72 m^2.

The cubic coefficient is less than 1.955. The bound is uniform in diameter: it applies even when m^3/diam(A) tends to zero. The independent interval bound in RESEARCH_DENSE_SIX_SUM_BOUNDS.md is stronger under its positive-density assumptions.

Let F(A) count oriented proper blocks (P,Q) with each of P,Q a three-element subset of A, disjoint, and sum(P)-sum(Q)=t. If F(A)=0, the ordered exception estimate below suffices. Otherwise maximize F(B)/|B|^3 over nonempty subsets B of A; write k=|B|>=6, F=F(B), theta=F/k^3. Removing a single vertex shows that every vertex in B has incident block degree at least theta (3k^2-3k+1). We will bound theta absolutely; F(A)/m^3<=theta.

## Opposite-role pairs have a complementary sum bound

For each ordered pair of distinct labels i,j in B let n_ij count blocks with i positive, j negative. Across these blocks, the remaining two positive labels per block are all distinct. Indeed a repeated positive x would repeat the signed triple consisting of positives i,x and negative j in two proper blocks at the same shift; B3 fixes its complementary signed triple, as in the checked mixed-atom packing argument. The two remaining negative labels per block are likewise all distinct. Thus each of these two label lists occupies 2 n_ij of the same k-2 labels in B excluding i,j. With H=max B-min B>0, subtraction of the missing lists yields

    n_ij |t-i+j| <= (k-2-2 n_ij) H.

Their respective used sums differ by n_ij(t-i+j); the sum of differences of two equal-size lists of real numbers in an interval of length H is at most that size times H. Put

    D=1-18F/[k(k-1)(k-2)].

Each block has nine opposite pairs, so D is the uniform ordered-distinct-pair mean of (k-2-2n_ij)/(k-2). It is at least the pair mean of |i-j-t|/(2H+|i-j-t|).

## A maximal-density subset cannot hide all its spread in an outlier

Let X_i=i-bar(B), R=max_i |X_i|, M1=k^(-1) sum_i |X_i|. Then R>=H/2. Fix a vertex v attaining R. For an incident block let eps_i be +1 or -1 according to its role. The block sum of eps_i X_i is t, since the two roles both have three labels. Multiply by the sign of eps_v X_v: for each incident block,

    R <= |t| + sum_(j in block with eps_j X_j opposing eps_v X_v) |X_j|.

For any fixed j unequal to v, if X_v and X_j have the same sign, that sum counts the two opposite-role orientations only. Each orientation has at most (k-2)/2 blocks by the preceding matching property. If X_v and X_j have opposite signs, that sum counts only the two same-role orientations. Each has at most (k-2)/3 blocks: fixing two positives and any one of the three negatives, or reversing all roles, gives a nonrepeating mixed triple. Labels with X_j=0 contribute nothing. Thus each j is counted at most k-2 times. Using the minimum degree of v gives

    M1 >= 3 theta (R-|t|)_+,

because (3k^2-3k+1)/(k(k-2))>3.

The ordered-distinct-pair law of i-j is symmetric, so its average of |i-j-t| is at least |t| and also at least its average of |i-j|. The latter is at least M1: for independent uniform i,j use Jensen conditionally on i, then note deleting the diagonal increases the mean. Since |i-j-t|<=H+|t|, write u=|t|/H to obtain

    D >= max(u, 3 theta (1/2-u)_+)/(3+u)
      >= theta/(2+7 theta).

The second bound follows by minimizing: the increasing branch u/(3+u) meets the decreasing branch 3theta(1/2-u)/(3+u) at u=3theta/[2(1+3theta)]. Also 18theta<=1-D because k(k-1)(k-2)<=k^3. Rearranging yields 126theta^2+30theta-2<=0, or theta<=(sqrt(53)-5)/42. Each proper block contributes exactly 36 orderings. Therefore 36 F(A)<=(6/7)(sqrt(53)-5)m^3.

For nonzero t the independently Lean-checked W34SixFiberCover.energy6_le_proper_plus_exceptions gives E6(A,t)<=36 F(A)+72m^2: it covers both repeated-coordinate classes and cross cancellations. Combining gives the asserted full bound. The maximal-subset and pair-complement portions of this improved constant are written mathematics here, not a formal Lean receipt. No assumed positive density or limiting spatial measure is used.
