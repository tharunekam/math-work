# Two-quadratic nonprincipal spectrum: macroscopic exclusion, rare-sector rigidity (G26)

## Scope and theorem

Continue the G26 six-eigenvalue classification from 005c7c0adcc546c8f10b7b1cffcd87ea439dc99e. This note treats actual C4-free irregular graphs of minimum degree d, order N=d^2+s, s=floor(d/2)+eta, eta=0 or 1. We assume exactly six distinct eigenvalues, no rational adjacency eigenvalues, and a quadratic principal irreducible factor. The previous G26 result supplies the last assumption for sufficiently large irregular graphs with at most six eigenvalues; the argument here does not need its proof.

**Intermediate theorem (strengthened to nonexistence in Section 7).** Along any unbounded sequence of such witnesses, eventually the nonprincipal distinct factors are two monic irreducible quadratics
[
 f_0=X^2-d,qquad g_0=X^2+4X-c,
]
where c is integral and c=o(d). The first factor has multiplicity m=(1/2+o(1))N, the second multiplicity n=T/4=(1/4+o(1))d, where T is the integral trace of the principal quadratic. The high-degree fraction tends to 1/2 and the fraction of original edges lying in triangles tends to 1. In particular, for sufficiently large square d no such all-irrational six-eigenvalue witness exists. Section 7 also excludes the final nonsquare rare sector. Spectra with integer eigenvalues, regular six-eigenvalue witnesses, and unrestricted witnesses at infinitely many Ramsey offsets remain unresolved.

An explicit intermediate result: if the two nonprincipal quadratics have traces +1 and -1, the witness is impossible for d>=10^6, without an assumed lower bound on their multiplicities. The central rank-four finite obstruction applies already for d>=100000 once their positive products satisfy b+c=2d-3.

## 1. Exact graph and energy ledger

For d>=6, counting disjoint second-neighborhood sets gives g_v(d-1)<=N-1, so all degrees g_v belong to {d,d+1}. For large d the graph is connected, since two components of minimum degree d each need at least d(d-1)+1 vertices. Put u_v=g_v-d, h=sum u, alpha=h/N. Define the closed-leave Q=J+dI-A^2. It is symmetric binary, diagonal 1-u, with row sums

    q=(d+s)1-d u-Au, 0<=q_v<=d+s<=2d,
    sum q=N(d+s)-(2d+1)h.

For high v, q_v=s-(Au)_v<=s. For low v, q_v>=s. The off-diagonal Q is the zero-common-neighbor leave, and (AQ)_vv counts original edges at v outside triangles, denoted delta_v.

The simple principal eigenvalue satisfies d<lambda<d+1 and lambda>=d+alpha. On vectors perpendicular to 1, A^2 has Rayleigh quotient at most d+max q<=3d, from A^2=J+dI-Q. By min-max, all other eigenvalues have absolute value <=sqrt(3d). The principal quadratic occurs once; let mu be its conjugate and T=lambda+mu its integral trace. For d>=16, d/2<=T<=2d, and S2=lambda^2+mu^2 lies in [d^2,d^2+5d+1].

The exact traces are

    tr A^2=Nd+h,
    tr A^4=N(2d^2-d)+(4d+1)h.

The latter follows from binary off-diagonal A^2 and summing ordered length-two walks with distinct endpoints. Hence for the energy E=sum_{x != lambda}(x^2-d)^2, counted with multiplicity,

    E=N(d^2-d)+(2d+1)h-(lambda^2-d)^2
      <= (3/2-2alpha)d^3+4d^2.                         (1)

Use lambda>=d+alpha, s<=d/2+1 and 0<=alpha<=1 in the expansion. In particular alpha<=3/4+O(1/d) and E=O(d^3). Also directly alpha<4/5 for d>=16 from sum q>=0.

If the four remaining distinct roots form one irreducible quartic, all have the same multiplicity M=(N-2)/4. The integral factor trace is -T/M, nonzero and tending to zero, impossible. Thus they form two quadratics; let their multiplicities be m,n, 2(m+n)=N-2.

## 2. Macroscopic mixed-sign sectors force the unit traces

Suppose both multiplicities are >=epsilon N on a subsequence. By (1), each root x of either quadratic satisfies ||x|-sqrt(d)|=O_epsilon(1). A one-sign factor has trace asymptotic to +2sqrt(d) or -2sqrt(d); a mixed-sign factor has bounded integral trace. If just one is one-sign, trace cancellation is impossible. If both are one-sign, the difference of the roots in each factor has squared magnitude equal to the positive nonsquare integral discriminant, at least 5. The squared deviations of the two absolute values from sqrt(d) sum to at least 5/2. Therefore each pair contributes at least (10-o(1))d to E, yielding E/(Nd)>=5-o(1), contrary to (1).

Both are mixed-sign, of the form X^2-tX-b with b>0. For one pair,

    E_pair=2(b-d)^2+(4b-2d)t^2+t^4, b=d+O(sqrt(d)).
    
Both bounded integral traces must be nonzero and opposite (otherwise T+m t1+n t2=0 contradicts T~d and m,n macroscopic). Write t1=a>0,t2=-e<0. The trace identity gives

    m a^2+n e^2=ae(m+n)+(a-e)(-T).

The energy bound implies ae<=3/2+o(1). Thus a=e=1, and alpha<=1/4+o(1).

## 3. Finite unit-trace coefficient pin and rank-four contradiction

Write f=(X^2-X-b)(X^2+X-c), b,c>0, w=c-b. The exact trace ledger is m-n=-T. For d>=10^6, m,n>=d^2/5 and E<=2d^3; hence |b-d|,|c-d|<=4sqrt(d), using the pair second moments. The pair energy formula gives E_pair>=2d-16sqrt(d). Summing yields E>=d^3-9d^(5/2), so alpha<=1/4+4.5/sqrt(d)+2/d<=27/100.

Let B=b+c-2d+3 (integer). The second moment gives

    h=S2-N-2d+2+(N-2)B/2+Tw.                           (2)

Here |S2-N-2d+2|<=4d, |B|<=9sqrt(d), |w|<=8sqrt(d). Consequently |alpha-B/2|<=18/sqrt(d)<=1/20. The integral pin is B=0, i.e. b+c=2d-3.

Assume this pin, even without the previous energy argument, and d>=100000. Let C0=-d+(9-w^2)/4. Exact polynomial identity:

    f(X)=(X^2-d)^2+2(X^2-d)+wX+C0.

Since f(A) has rank 2, set

    R=Q^2-2Q+wA+C0 I.
    f(A)-R=(N+2)J-JQ-QJ.

The latter has image in span(1,Q1), so rank R<=4. Also ||R||<=9d^2, using max q<=2d, ||A||<=d+1, |w|<=b+c<2d and |C0|<=2d^2. For every high vertex,

    R_vv=q_v+C0<=-d/4.

The principal high-degree submatrix has rank <=4 and norm <=9d^2, so its trace has absolute value <=36d^2; hence h<=144d. Now (2) with B=0 and d/2<=T gives |w|<=296. But exactly

    tr R=N(s+(1-w^2)/4)-(2d-1)h.

For d>=100000, s>=d/2-1, so s+(1-w^2)/4>=d/4. Therefore tr R>=N d/4-288d^2>36d^2, contradicting rank and norm. This excludes the whole macroscopic two-factor sector. It is a graph-level diagonal/rank obstruction, not a scalar moment-only bound.

## 4. One rare factor and a centered affine obstruction

After relabeling, n=o(N), m~N/2; otherwise a subsequence would have both multiplicities macroscopic. The bulk factor is mixed-sign (a one-sign bulk would have trace of order N sqrt(d) with no compensating rare sector). Let its trace a be integral and bounded, product -b. Its pair energy gives |a|<=1 for large d. If both factors are mixed-sign, the rare trace t satisfies

    d t^2 <= 2 E_pair

by comparing absolute values to sqrt(d) and using Cauchy. Thus n|t|<=sqrt(2 n E/d)=o(N), forcing a=0.

Suppose instead a!=0 and the rare factor is one-sign. Its trace t satisfies n|t|~|a|N/2, so n=Omega(N/sqrt(d)). Its two roots have squares d+O(d^(3/4)), hence t/sqrt(d) tends to -2a and n~N/(4sqrt(d)). The third moment from the principal root, the bulk pair (a^3+3ab), and the rare pair yields

    tr(A^3)/(Nd) -> 1 + (3/2)a - (1/2)a = 1+a.

This lies in [0,1] asymptotically, because an edge of a C4-free graph is in at most one triangle. Therefore a=-1, t~2sqrt(d), and the triangle-edge fraction tends to zero. Every high vertex has at least d(d+1)-(N-1)=d-s+1 triangle edges by counting its original and second-neighborhood union; hence alpha->0.

We now exclude this last nonzero bulk trace case. Write the quartic product as F=X^4+A3 X^3+A2 X^2+A1 X+A0, where the bulk X^2+X-b and rare X^2-tX-c give

    A3=1-t, A2=-(b+c+t), A1=bt-c, A0=bc.
    A3=Theta(sqrt(d)) in magnitude, A2=O(d),
    C_A=d A3+A1=d+t(b-d)-c=O(d), C0=d^2+d A2+A0=O(d^2).

Put P=I-J/N. Exact double-centering gives

    P F(A) P = P [ Q^2-A3 AQ-(2d+A2)Q+C_A A+C0 I ] P.  (3)

Its Frobenius norm is O(N): the only surviving F(A) eigenvalues are F(lambda)=O(d^4) and F(mu)=O(d^2). For a unit principal vector v, the block decomposition relative to 1/sqrt(N) and its perpendicular space gives ||Pv||=O(1/d), since ||P A 1/sqrt(N)||^2=alpha(1-alpha)<=1/4 and ||PAP||<=sqrt(3d). The principal term of P F(A) P thus has Frobenius norm O(d^2); the conjugate term does too.

Call ordered pairs ordinary when i!=j and A_ij=Q_ij=0. They have density 1-O(1/d). On ordinary pairs, the mean absolute values of P Q^2 P, (2d+A2)P Q P, C_A P A P, C0 P I P are each O(1), the first because Q^2 is nonnegative with total sum <=N(d+s)^2 and the others from row-sum bounds on the removed additive means. By (3) and |A3|->infinity,

    N^-2 sum_ordinary |(P A Q P)_ij| -> 0.

For M=AQ, its row sums M1=(d+s)(d1+u)-dAu-A^2u and column sums M^T1=d(d+s)1-d^2u-dAu+Qu. After division by N, both vectors converge in mean absolute distance to 3/2: the sums of their absolute deviations from d(d+s)/N are bounded by O(d^2 h/N^2)=O(alpha). The grand mean converges to 3/2 as well. Therefore M_ij converges in mean absolute distance on ordinary pairs to 3/2. This is impossible because M is integral, so |M_ij-3/2|>=1/2 at every pair. This completes exclusion of all nonzero bulk traces.

## 5. Zero bulk trace: bounded rare trace and spectral sign

Now the bulk is X^2-b, with b positive integral; the rare factor is X^2+kX-c with positive integral k since T=kn and T>0. In particular n<=2d. There is an independent quantitative lower bound: Q-(d-b)I has rank<=2n+3, norm<=4d (b<=3d) and squared Frobenius norm >=Nd/15, since at least N/5 vertices are low and each has >=s-1>=d/3 off-diagonal leave neighbors for d>=16. Hence rank>=d/240 and n>=d/960 for d>=1440. Thus 1<=k<=1920 and n=Theta(d).

Write r=d-b. The exact second moment is

    Nd+h=S2+(N-2)b+n(k^2+2c-2b).

It implies r=O(1), since n=O(d), S2=O(d^2), and both rare squares are <=3d. Along any subsequence pass to fixed integers k,r and limits gamma=c/d, alpha. Here gamma>=0 because a one-sign rare pair of bounded trace has bounded roots; if mixed, c>0. Moreover gamma<=3, and

    alpha=1-r+2(gamma-1)/k.                              (4)

In fact gamma<=1. The symmetric matrix X=dI-A^2 has an eigenspace of dimension 2m at r, and the two rare eigenspaces have dimension n each. Adding J to form Q retains each eigenspace on its intersection with 1-perp, losing at most one dimension per space. Thus all but at most five eigenvalues of Q are r and d-nu_i^2, where nu_i are the rare roots. If gamma>1, both latter eigenvalues are -(gamma-1+o(1))d with multiplicity >=n-1=Theta(d), while bulk eigenvalues are bounded and the at-most-five exceptions have magnitude <=2d. The cubic trace of Q is then negative of order d^4, contrary to Q entrywise nonnegative. Hence 0<=gamma<=1.

Because the bulk pair has trace zero, the exact triangle count comes from S3=lambda^3+mu^3 and n[-k^3-3kc]. These give tr A^3=d^3+O(d^2); the total unmatched original degree sum delta is O(d^2).

## 6. Rank-five trace elimination leaves one rare sector

For F=(X^2-b)(X^2+kX-c) write

    R=Q^2-k AQ-(2d-b-c)Q+k(d-b) A+(d-b)(d-c) I.
    
Here f(A)-R has image in span(1,Q1,A1); thus rank R<=5 and norm O(d^2). (The matrix need not be symmetric; the absolute trace bound rank*operator norm follows from its singular values and applies also to principal submatrices.) The exact sign of the A coefficient is k(d-b), from d A3+A1=kd-kb. On the diagonal Q^2 gives q, AQ gives delta, A gives zero. The global trace divided by Nd, using tr Q=N-h, sum q=N(d+s)-(2d+1)h and sum delta=O(d^2), yields

    0=3/2-2alpha+(r-1+alpha)(1-gamma).                   (5)

Eliminating (4) gives

    gamma^2=1+k(r-1/4).                                 (6)

Since 0<=gamma<=1 and k>=1, integer r must be zero: r>=1 makes RHS>1, and r<=-1 makes RHS<0. Then k<=4, gamma=sqrt(1-k/4), and alpha=1-2(1-gamma)/k=1-1/[2(1+gamma)] is positive. On the high and low principal blocks, divide the bounded trace by their respective sizes times d. Let a_H,a_L be subsequential limits of mean (Au)_v/d on each class. Their diagonal trace identities give

    a_H=1/2, a_L=1/2+gamma.

Because a_L<=1, gamma<=1/2, so k is 3 or 4. If k=3, gamma=1/2 and alpha=2/3. For the high vertices their mean number of low original neighbors is (1/2+o(1))d. Counting ordered pairs of low neighbors of high vertices (unique common neighbor) and applying Cauchy gives

    |H| (mean_low_degree_H)^2-|H| mean_low_degree_H <= |L|(|L|-1).

After division by N d^2, this requires alpha/4 <= (1-alpha)^2, which fails at alpha=2/3. Thus k=4, gamma=0, alpha=1/2.

This subsequence argument forces r=0 and k=4 eventually along every unbounded all-irrational six-eigenvalue sequence, with c/d->0. The final factor X^2-d must be irreducible, so d cannot be a perfect square. N is necessarily even and T divisible by four. The nonsquare rare branch is not yet excluded.

## Verification and limits

The graph theorem is a mathematical proof. The strict Lean module BulkQuadraticRank verifies finite polynomial, trace, integral coefficient, binary-row and rank-budget scalar steps of Section 3, not the entire asymptotic spectral extraction. Computational controls should be checked as genuine small graphs and separate synthetic ledgers; no near-band large realization is asserted. Existing G16 and W103 contributions are preserved. External novelty is not comprehensively certified. No prize filing is authorized by this partial result.

## 7. Final elimination: bounded negative inertia makes Q positive semidefinite

The remaining sector from Section 6 is f0=X^2-d, g0=X^2+4X-c with c=o(d), n=T/4~d/4, alpha->1/2. Here is a further argument eliminating it, including nonsquare d. In particular the intermediate rare-sector statement is sharpened to **no all-irrational irregular six-eigenvalue witnesses at either nearest-square band for sufficiently large d** (assuming the quadratic principal factor, supplied by G26).

Let X=dI-A^2, so Q=X+J. Since the rare roots nu_1,nu_2 have squares o(d), X has at most two negative eigenvalues, only the principal conjugate sector can contribute them. Hence Q has at most two negative eigenvalues.

### 7a. General bounded-inertia zero-row lemma

For a symmetric binary matrix Q with max row sum M, and p negative eigenvalues counted with multiplicity, at most (p+2^p-1)M of its zero-diagonal rows can be nonzero.

Proof: among zero-diagonal indices choose a maximal set S with Q[S,S]=0 and with independent Q columns. If |S|=a, the cross pairing of the coordinate vectors e_s with arbitrary vectors has rank a. Choose a dual family for this pairing; on the combined 2a-dimensional subspace the symmetric form has block [[0,I],[I,D]]. This has a negative directions by congruence (complete the square). Thus a<=p. Every zero-diagonal index outside the union of the Q-neighborhoods of S has its column in the span of S by maximality. This span has at most 2^a distinct binary vectors, by choosing a independent coordinate rows. Each nonzero vector can occur as a column at most M times, since some coordinate of it is 1 and Q is symmetric. The neighborhood union costs at most a M additional indices. This proves the bound, including a=0.

Apply with p<=2 and M<=2d. All but O(d) high vertices have Q row zero; write Z for these high isolates, |Z|~N/2. This uses actual zero-diagonal rows, not a relaxation of the degree distribution.

### 7b. Trace cancellation improves the rare product scale

As in the preceding G26 isolate lemma, write t=1-u, w=A(u-alpha 1). The centered norm bound gives ||w||^2<=3d ||u-alpha 1||^2=O(Nd). At z in Z the row identity q-dt=s1-Au gives w_z=s-alpha d-alpha. Since |Z|~N/2,

    s-alpha d=O(sqrt(d)), sum_v(q_v-d t_v)^2=O(Nd).     (7)

The inherited rare Q eigenvalues are y_i=d-nu_i^2, each with multiplicity at least n-1; Q also has at least 2m-1 zeros, with at most five exceptional eigenvalues of magnitude <=2d. For K=Q^2-(d-c)Q, use nu_i^2=c-4nu_i and nu_1+nu_2=-4:

    sum_i y_i(y_i-(d-c))=4 sum_i nu_i(d-nu_i^2)
                        =-16d+256+48c=O(d).

Multiplying by n-1 and adding the at-most-five exceptions shows tr K=O(d^2), even though K need not have bounded rank. The binary row identity is

    tr K=sum_v(q_v-d t_v)+c |L|.

By (7) and |L|~N/2, it follows that c=O(sqrt(d)).

### 7c. The principal conjugate is bounded

Let k0=T-d, P0 the integral principal quadratic product, and p0=d k0-P0. Then k0=O(sqrt(d)) and p0=O(d) because lambda=d+epsilon, 0<epsilon<1, mu=k0-epsilon and p0=(d-k0)epsilon+epsilon^2. The second moment identity is exact:

    S2=d^2+k0^2+2p0,
    h=S2-2d+((d+k0)/4)(16+2c-2d).

Using c,k0=O(sqrt(d)) gives

    h=d^2/2+(c-k0)d/2+O(d),
    tr Q^2=N(d+s)-(2d+1)h
           =d^3/2+(k0-c)d^2+O(d^2).

On the other hand the two rare roots give

    y_1^2+y_2^2=2d^2-2d(16+2c)+256+64c+2c^2
                =2d^2-4cd+O(d).

Subtracting n(y_1^2+y_2^2) from tr Q^2 costs only O(d^2) by the inherited multiplicities and the at-most-five exceptions. Since n=(d+k0)/4, this implies

    tr Q^2=d^3/2+(k0/2-c)d^2+O(d^2).

Comparison gives k0=O(1), hence mu=O(1). Now X has exactly one negative eigenvalue, the principal lambda sector.

### 7d. One negative direction and one isolate force Q PSD

Take z in Z. Q e_z=0, X e_z=-1 and e_z^T X e_z=-1. For every w perpendicular to 1, e_z^T X w=0. Since X has only one negative eigenvalue and e_z is already a negative direction, X is nonnegative on 1-perp (otherwise its orthogonal two-dimensional span with e_z is negative definite). On that subspace Q and X have identical quadratic forms. Every vector decomposes as a multiple of e_z plus a vector perpendicular to 1, and Q e_z=0; therefore Q is positive semidefinite.

A positive semidefinite binary symmetric matrix has an integral spectrum: each zero-diagonal row is zero, and for two diagonal-one indices with Q_ij=1 the quadratic form of e_i-e_j is zero. Hence Q(e_i-e_j)=0 and the two rows coincide. After reordering, Q consists of zero rows and disjoint all-one square blocks. The eigenvalues of each block are its integral size and zero.

But g0=X^2+4X-c is irreducible over Q. Each nu_i is irrational, so y_i=d-nu_i^2=d-c+4nu_i is irrational. Each y_i occurs as a Q eigenvalue at least n-1>=1 times. Contradiction.

This completes the all-irrational irregular six-eigenvalue exclusion at both nearest bands. With the preceding G26 principal-degree and five-eigenvalue exclusions, any sufficiently large irregular six-eigenvalue witness must have a rational (hence integer) nonprincipal adjacency eigenvalue. The new step is the bounded-inertia zero-row count followed by spectral trace cancellation and the exact PSD reduction. It does not exclude the integer-containing spectra, regular six-eigenvalue family, higher fixed offsets, or the unrestricted Ramsey root.
