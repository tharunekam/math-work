# G26: linear rank obstruction for two integral absolute eigenvalue magnitudes

Status: mathematical proof, not an end-to-end Lean proof of the graph theorem or Erdős 552(ii). The auxiliary strict checker is a separate record. No assertion of external novelty or existence of large graph controls.

## Theorem

Let h tend to infinity through positive integers and let d=h^2+theta*h+o(h) be integer, with fixed rational 0<theta<2. Let theta=p0/q0 be in lowest terms, q0>0. Fix j>=0 and eta in {0,1}. Suppose G is an actual simple C4-free graph of minimum degree at least d on

    N=(d+j)^2+floor((d+j)/2)+eta.

For any two nonnegative integer magnitudes m,n (not necessarily different), let r count, with multiplicities, nonprincipal adjacency eigenvalues outside {m,-m,n,-n}. Then along every such sequence,

    liminf r/d >= 1/[36*q0^4*(2*j+3/2)^3].

At the center theta=1 (including every fixed shift d=h(h+1)+ell, or any ell=o(h)), the stronger bound is

    liminf r/d >= 9/[64*(2*j+3/2)^3].

For j=0, theta=1 the bound further improves to

    liminf r/d >= 14/243.

In particular this excludes, for sufficiently large d in each of these regimes, a quadratic-principal six-eigenvalue irregular witness whose four other distinct eigenvalues are integers of at most two absolute values. The argument also applies to regular graphs and to spectra with a growing exceptional sector smaller than the stated linear bound. It does not exclude arbitrary sets of four integer roots with three or four absolute values, arbitrary spectra, or prove universal forbidden orders.

## 1. Exact closed-leave reduction

Write t=N-d^2, beta=2*j+1/2, u_v=deg(v)-d, alpha=N^{-1} sum_v u_v, and H_v=(Au)_v. The disjoint sets N(w) minus {v}, for w in N(v), give (d-1)deg(v)<=N-1. Hence u_v is a nonnegative bounded integer (uniformly for fixed j); at j=0 it is 0 or 1 for d>4.

Set Q=J+dI-A^2. Off-diagonal entries of Q are zero or one and Q_vv=1-u_v. Its signed row sum q_v and square diagonal satisfy

    q_v=t+d-d*u_v-H_v,
    (Q^2)_vv=q_v+u_v(u_v-1).

In particular the maximum absolute row sum of Q is at most t+d+O(1), and

    ||Q||_F^2=N(t+d)-(2d+1)N*alpha.

Indeed sum H_v=sum deg(v)*u_v=d*N*alpha+sum u_v^2; the diagonal correction u_v(u_v-1) cancels the surplus squares. The operator norm is bounded by the maximum absolute row sum because Q is symmetric.

For every x perpendicular to the all-ones vector,

    ||Ax||^2=x^T A^2 x=d||x||^2-x^T Q x <= (d+||Q||_op)||x||^2.

Min-max applied to A^2 bounds every adjacency eigenvalue except the unique positive largest one in absolute value by sqrt(d+||Q||_op)=O(sqrt(d)). The Rayleigh quotient of the all-ones vector is at least d, so for large d this largest eigenvalue is indeed unique in absolute value. Taking x=u-alpha*1 gives the exact centered high-neighbor estimate

    sum_v (H_v-alpha*(d+u_v))^2 <= (d+||Q||_op) sum_v (u_v-alpha)^2 = O(Nd).

Thus the normalized error has mean absolute size O(d^(-1/2)) after division by d.

## 2. Rank transfers to a sparse quadratic in the closed leave

Put a=m^2, b=n^2, c=a+b-2d, p=(d-a)(d-b), and

    F=(A^2-aI)(A^2-bI),   R=Q^2+cQ+pI.

Then rank F<=r+1. Direct expansion, without assuming A and J commute, gives

    F-R = J*(J-Q+(d-b)I) + ((d-a)I-Q)*J,

so rank R<=r+3. The exact diagonal is

    R_vv=q_v+u_v(u_v-1)+c*(1-u_v)+p.

For a real symmetric matrix R, diagonal absolute sum is at most its nuclear norm, which is at most sqrt(rank R)*||R||_F by Cauchy-Schwarz on the nonzero eigenvalues. The first inequality follows by expanding each diagonal entry in an orthonormal eigenbasis and applying the triangle inequality.

To prove the liminf bound it suffices to work on a subsequence with r/d bounded, since unbounded ratios cannot be counterexamples. In that subsequence at least one magnitude occurs. If one does not occur, replace it by the other without changing r; the polynomial is then allowed a repeated root. Therefore a,b=O(d), c=O(d). The diagonal of Q^2+cQ is O(d) uniformly, and its Frobenius norm is at most (||Q||_op+|c|)||Q||_F=O(sqrt(N*d^3)). Consequently

    N*(|p|-O(d)) <= sqrt(O(d))*(O(sqrt(N*d^3))+|p|*sqrt(N)).

Since N~d^2, absorbing the O(d^(-1/2))*|p| term after division by N proves p=O(d).

All integer squares have distance at least (min(theta,2-theta)+o(1))*h from d. The product bound therefore forces both |d-a| and |d-b| to be O(h), so m=h+k, n=h+l with bounded integer k,l. Pass to a further subsequence with k,l fixed and with alpha convergent. Then

    c=O(h),
    p/d -> P=(theta-2*k)(theta-2*l).

## 3. A general arithmetic diagonal obstruction

Using the centered neighbor estimate, the mean absolute difference between R_vv/d and K-alpha-u_v tends to zero, where K=beta+1+P. For the finite uniform distribution U=u_v, write L=E|K-alpha-U|, with E U=alpha. Jensen gives |K-2*alpha|<=L, and dist(K-alpha,Z)<=L. If z is a nearest integer to K-alpha, then

    dist(K,Z)<=|K-2z|<=|K-2alpha|+2|K-alpha-z|<=3L.

For rational theta=p0/q0, each numerator p0-2*k*q0 is coprime to q0. The product P therefore has reduced denominator q0^2. It cannot have reduced denominator 2. Because beta+1 is half-integral and not integral, K is not an integer and dist(K,Z)>=1/(2*q0^2). Hence liminf of the normalized diagonal absolute sum is at least 1/(6*q0^2).

There is a stronger uniform bound when K is half-integral (not integral), as it is for theta=1. Translate U by an integer, changing K by twice that integer, and if needed reflect U to 1-U; the cost is unchanged and K reduces to 1/2. For alpha outside [0,1/2], Jensen already gives L>=1/2. For alpha in [0,1/2] put C=1/2-alpha. For every integer z,

    |C-z| >= C+(1-2C)z.

Indeed for z<=0 the difference is -2(1-C)z>=0; for z>=1 it is 2C(z-1)>=0. Taking expectation gives

    L>=1/2-alpha+2alpha^2=3/8+2(alpha-1/4)^2>=3/8.

This uses actual integral degree surpluses, not a continuous degree histogram. More generally, for any fixed real theta in (0,2), sublinear r would force almost all degree surpluses to be one fixed integer k0 along a subsequence, and P=2*k0-(beta+1). Indeed vanishing L forces K integer by the preceding distance inequality, forces alpha=K/2, and forces concentration on this integer. Thus only square-gap positions solving this explicit quadratic equation in theta could survive a sublinear rank hypothesis.

## 4. Linear rank lower bounds, including every fixed offset

The norm estimate gives

    ||R||_F <= (||Q||_op+|c|)||Q||_F+|p|sqrt(N).

Using c=O(sqrt(d)), p=O(d), ||Q||_op<=(beta+1+o(1))d and the exact Frobenius identity gives

    limsup ||R||_F^2/(N*d^3) <= (beta+1)^3.

If L0 is either positive diagonal lower bound above, then

    (rank R)/d >= (sum |R_vv|)^2/(d*||R||_F^2),

and N/d^2 tends to 1. Thus liminf r/d>=L0^2/(beta+1)^3 (the rank correction of 3 disappears). This is the claimed all-fixed-offset bound. The argument along a bounded-ratio subsequence establishes the full liminf; no explicit finite universal threshold is claimed.

## 5. Improved constant in the nearest bands

For j=0, u is binary. For high-degree vertices, Q has zero diagonal and q_v=t-H_v>=0, so H_v<=t. If alpha>0, average the centered error over just the alpha*N high vertices using Cauchy-Schwarz and sum(u-alpha)^2=N*alpha*(1-alpha):

    alpha*(d+1) <= t+sqrt((d+||Q||_op)*(1-alpha)).

Hence every subsequential limiting alpha=x is in [0,1/2]. At theta=1 the limiting P=(1-2k)(1-2l) is odd. The limiting normalized absolute diagonal sum is exactly

    (1-x)*|P+3/2-x|+x*|P+1/2-x| >= B(x)=2x^2-x+1/2.

For P>=-1 use |z|>=z in the first term and |z|>=-z in the second. The result is B(x)+(1-2x)(P+1)>=B(x). For P<=-3 use |z|>=-z in both terms; the result is -P-3/2+2x>=3/2>=B(x).

Retaining the exact Frobenius norm identity now yields

    limsup ||R||_F^2/(N*d^3) <= (9/4)*(3/2-2*x).

The denominator is positive on [0,1/2]. The exact factorization

    B(x)^2-(14/243)*(9/4)*(3/2-2*x)
      = (6*x-1)^2*(6*x^2-4*x+3)/54 >= 0

proves liminf r/d>=14/243. The scalar minimum is attained at x=1/6, not claimed realized by an actual graph.

## Scope

This is an asymptotic lower bound on the exceptional spectral multiplicity for two integer absolute values, uniformly in the chosen magnitudes. It is different from a modular lower bound on the number of distinct eigenvalues and does not depend on a degree of a characteristic factor being irreducible. It excludes a concrete six-distinct-eigenvalue subfamily at infinitely many reference degrees for every fixed Ramsey offset, but not all graphs at those orders. The unrestricted root remains open. Historical W103 attribution and previous G16 results are unchanged.
