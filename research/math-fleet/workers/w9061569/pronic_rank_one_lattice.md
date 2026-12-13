# G26: diagonal retention and the rank-one quarter-lattice obstruction

## Statement

Let d=h(h+1) tend to infinity, N=d²+d/2+eta, eta in {0,1}, and G be a simple C4-free graph with minimum degree at least d. Suppose four distinct integral nonprincipal adjacency roots are h,-h-1,z,w, where t=z+w is fixed and nonnegative; r counts all other nonprincipal eigenvalues with multiplicity.

1. If r=o(sqrt(d)), the preceding closed-leave-cubic theorem can be sharpened to t in {3,5}, with a=(t+1)/2 in {2,3}, z=h+a,w=-h+a-1 and p=q=1/[16a(a-1)], rho=1/[4(a-1)]. In particular the t=7 profile is now excluded for sub-square-root residual.
2. In any such surviving sequence,
       liminf [ sum_exceptional (d-x²)^4 / N² ] >= 1/16.
3. There is no such sequence with r<=1. Thus for each fixed nonnegative t, all sufficiently large exact-pronic nearest-band witnesses having these four distinguished roots have r>=2. In particular an irregular six-distinct-eigenvalue witness with quadratic principal irreducible factor and these four integral roots is impossible: the principal conjugate has multiplicity one, so r=1. This does not settle other bulk roots, varying or negative t, r>=2, higher offsets or the unrestricted Ramsey theorem.

The proof uses actual nonnegative graph matrices, integer entries and signless energy, not a finite enumeration of possible graph spectra.

## 1. Retaining the diagonal in the mixed-cube bound

Use the preceding note's notation, u_v=deg(v)-d in {0,1}, alpha=mean u, Q=J+dI-A² binary symmetric nonnegative, s_v=row sum Q, q_v=(A³)_vv (triangle-edge degree). Then

    (AQ)_vv=deg(v)-q_v,       (Q²)_vv=s_v,
    s_v=N+d-d²-d*u_v-(Au)_v.

Both AQ and Q² are nonnegative. Consequently the exact graph inequality is

    tr(AQ³) >= sum_v (deg(v)-q_v)*s_v.                         (1)

By the previous result, r=o(sqrt(d)) forces alpha->0 and a=c in {2,3,4}. The mean absolute difference of s_v/d from 3/2 tends to zero: the row formula and sum_v(Au)_v=(d+1)sum_v u_v show this directly. Since 0<=deg(v)-q_v<=d+1, the right side of (1) divided by N*d² tends to (3/2)(1-rho). The preceding exact principal centering gave the mixed-cube limit 39/8-a-1/[4(a-1)], with rho=1/[4(a-1)]. Their difference is

    27/8 - a + 1/[8(a-1)].

This is strictly negative for a>=4. In particular a=4 gives the upper limit 19/24 and diagonal lower limit 11/8, a contradiction. Only a=2,3 remain for sub-square-root r.

## 2. New integer-entry obstruction

Write k=2(a-1), s0=(2a-1)d and define the entrywise integral matrix

    S=Q²+k A Q.

The crucial scalar polynomial is f(x)=(d-x²)²+k*x*(d-x²). On the four distinguished roots the differences f(x)-s0 are O(h), uniformly for the fixed a. For example f(h)-s0=-(2a-1)h; the shifted roots have the exact linear-in-h expressions recorded in PronicRankOneLattice.lean. No hypothesis of equal multiplicities is needed for this clustering.

Let lambda be the Perron eigenvalue and P its orthogonal projection. By the earlier principal centering argument, e=1/sqrt(N) times the all-ones vector satisfies ||(I-P)e||=O(sqrt(alpha)/d), lambda=d+o(1), and ||J-NP||op=o(d), rank at most two. Put

    Q_*=dI-A²+NP.

This commutes with A, has principal eigenvalue q0=N+d-lambda²=(3/2+o(1))d, and nonprincipal eigenvalues g_x=d-x². We have ||Q-Q_*||op=o(d), rank<=2, and both Q,Q_* have norm O(d). In particular ||Q²-Q_*²||F=o(d²) by the two-term expansion with rank at most four, and ||AQ-AQ_*||F=o(d²) by rank at most two. Thus S can be replaced by S_*=Q_*²+k A Q_* with Frobenius error o(N).

On the principal space, (q0²+k lambda q0-s0)/N tends to C=9/4+3(a-1)=3a-3/4, and replacing NP by J has Frobenius error o(N) at this coefficient scale. On the distinguished sector, after subtracting s0 I the Frobenius norm is O(sqrt(N)*h)=o(N). Every exceptional |x|=O(sqrt(d)) and |g_x|=O(d), so replacing f(x)-s0 by g_x² has Frobenius error O(sqrt(r)*d^(3/2))=o(N) when r=o(sqrt(d)). With orthonormal exceptional eigenvectors v_x (including multiplicity), we obtain

    || S-s0 I-C J - sum_exceptional g_x² v_x v_x^T ||F = o(N).  (2)

The off-diagonal entries of S are integers and C is always a quarter-integer with fractional part 1/4. Therefore

    ||S-s0 I-CJ||F² >= N(N-1)/16.

The exceptional rank decomposition in (2) is orthogonal in Frobenius inner product, proving the fourth residual energy lower bound in the statement. In particular r=0 is impossible.

## 3. Rank one: a sharp arithmetic limit

Suppose there is an infinite sequence with r=1. Let mu be the one exceptional eigenvalue and v its unit eigenvector. Set g=d-mu² and X_i=g*v_i, using coordinates indexed by vertices. The empirical probability measure of X_i has mean o(1) and second moment g²/N. Indeed

    |mean X| = |g|/sqrt(N) * |<v,e>| = o(1).

A sharper nonprincipal bound follows directly from Q's row cap s_i<=N+d-d²=(3/2+o(1))d. Min-max on e-perp gives mu²<=d+max s_i; thus -((3/2+o(1))d)<=g<=d. The empirical second moments are bounded by 9/4+o(1).

Pass to a weakly convergent subsequence of these probability measures (tightness follows from the uniform second-moment bound). Denote the limiting law by nu. Its mean is zero by uniform integrability of first moments, and its second moment is at most 9/4 by lower semicontinuity. From (2), the average squared distance of C+X_i X_j to the integers over i != j tends to zero. The diagonal has proportion 1/N; the bounded continuous squared-distance function therefore also has zero expectation in the limit of the product empirical measures. Hence for every pair x,y in the support of nu,

    C+x*y is an integer.                                      (3)

The support-wide assertion follows by continuity, since otherwise an open product neighborhood of support points has positive measure and positive squared-distance cost.

In particular x cannot be zero; 4x² is a positive integer congruent to 3 modulo 4. Since nu has zero mean and no zero in its support, both positive and negative support points exist. For x>0,y<0 in the support put U=4x²,V=4y²,W=4|xy|. By (3) these are positive integers with U,V congruent to 3, W congruent to 1 modulo 4, and U*V=W². The cases W=1 and W=5 are impossible: U,V>=3, and all positive divisors of 25 are congruent to 1 modulo 4. Therefore W>=9.

Let A0 be the least positive support point and B0 the least magnitude of a negative support point; these exist because the support is closed and all magnitudes are at least sqrt(3)/2. We have A0*B0>=9/4. For any support point x,

    (x-A0)(x+B0)>=0.

Taking expectation and using mean zero gives E_nu X²>=A0*B0>=9/4. All inequalities must be equalities by the upper bound. The zero nonnegative integrand then forces nu to be supported exactly on {A0,-B0}, with A0*B0=9/4. In the equality case U*V=81, U,V congruent to 3 mod 4, so {U,V}={3,27}. Thus the two magnitudes are sqrt(3)/2 and 3 sqrt(3)/2, in either order, with probabilities 3/4 and 1/4 in the order of the smaller and larger magnitude. They are unequal. This sharp arithmetic profile is itself realizable as a rank-one quarter-lattice array; it is the graph condition below that rules it out.

Also E_nu X²=9/4 forces g²/N->9/4 along this subsequence, since the empirical second moments have limsup at most 9/4. Since g<=d and N/d²->1, necessarily g/d->-3/2.

## 4. Rank one: actual graph signless energy contradiction

The symmetric nonnegative closed leave Q has the exact identity

    E = sum_ij Q_ij (X_i+X_j)²
      = 2 sum_i s_i X_i² + 2 X^T Q X.

Because v is an A-eigenvector, Q=J+dI-A² gives X^T Q X=g||X||²+(sum_i X_i)². The row cap, g/d->-3/2 and ||X||²=g²=O(N) imply

    E <= 2(max s_i+g)||X||² + 2(sum_i X_i)² = o(Nd).

For the last term, (sum X_i)²=g² N |<v,e>|²=O(alpha*N)=o(N), using the principal projection estimate.

On the other hand, all but o(N) coordinates X_i lie arbitrarily close to the two support values A0,-B0, by weak convergence. Every pairwise sum of those two values is nonzero because the magnitudes are unequal. Choose fixed sufficiently small neighborhoods so that any two coordinates in their union have |X_i+X_j|>=delta for some fixed delta>0. The exceptional o(N) vertices meet only o(Nd) ordered Q-weight, by the row cap and symmetry. Moreover sum_ij Q_ij=(3/2+o(1))*Nd, by alpha->0 and the exact row-sum formula. It follows that

    E >= delta²*((3/2+o(1))*Nd),

contradicting E=o(Nd). This eliminates r=1.

The result rules out the entire fixed-nonnegative-trace exact-pronic bulk pair subfamily of irregular six-distinct-eigenvalue witnesses with a quadratic principal factor. It does not claim a general six-eigenvalue exclusion outside those hypotheses, nor rule out r=2 or more.

## Verification scope

The finite audit verifies the diagonal ledger and nonnegative bound on actual consecutive-degree C4-free controls, exact signless identities, quarter-distance checks, the polynomial clustering identities, modular equality classification, and a rationally scaled positive rank-one quarter-lattice example. The latter uses X=sqrt(3)/2 times (1,1,1,-3), for which the quarter-lattice array is integral, variance=9/4, but each pairwise sum has squared magnitude at least 3. It is not a graph spectrum. The weak-limit argument, Frobenius centering and full graph-to-asymptotic theorem are mathematical rather than end-to-end Lean. Only the separate audited auxiliary declarations are formalized.

## 5. Rank-two boundary: an exact positive algebraic control

The rank-one saturation argument does not automatically extend to rank two. For a three-point law with weights pi=(1/2,1/4,1/4), take the Gram matrix

    G = (1/4) [[3,-5,-1],[-5,11,-1],[-1,-1,3]].

Its entries are all 3/4 modulo 1. It is positive semidefinite of rank two: its leading 2-by-2 minor is 1/2, and G*pi=0. For D=diag(pi), the eigenvalues of G*D are 0,1,1/4 (eigenvectors (1,1,1),(-1,2,0),(-1,-1,3)). Thus the law has mean zero, covariance eigenvalues 1 and 1/4, both within the 9/4 cap, without saturation. These are compatible with the prospective residual eigenvalue ratios g/d=1,-1/2. Even the nonnegative row-cap transport condition alone can be accommodated: the matrix

    T = [[1,0,1/2],[0,1,1/2],[1,1/2,0]]

has row sum 3/2, D*T symmetric, and the same eigenvectors with eigenvalues 3/2,1,-1/2. This can be checked by multiplying the displayed rational matrices. It is not a claimed C4-free graph or adjacency realization. Additional graph identities are necessary for a rank-two exclusion; the preceding rank-one result does not settle it.
