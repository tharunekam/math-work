# G26: two nonnegative closed-leave moments eliminate all but three fixed positive traces

## Statement and scope

Let d=h(h+1) tend to infinity through exact pronic degrees, N=d²+d/2+eta, eta in {0,1}, and G be a simple C4-free graph of minimum degree at least d. Assume the nonprincipal adjacency spectrum contains four distinct integral roots h,-h-1,z,w with fixed nonnegative trace t=z+w. Let r count all other nonprincipal eigenvalues with multiplicity.

Combining the preceding pronic_bulk_pair.md theorem with the new arguments below, if r=o(sqrt(d)), necessarily t belongs to {3,5,7}. In particular for every fixed t not in this set, liminf r/sqrt(d)>0 (along any such graph sequence; no explicit new constant extracted). This eliminates the t=2 profile and every fixed even trace, as well as every fixed odd trace >=9. The remaining profiles have equal outward shifts a=c=(t+1)/2, z=h+a, w=-h+a-1, limiting multiplicity fractions p=q=1/[16a(a-1)] and rho=1/[4(a-1)]. This is an exclusion of a restricted spectral family, NOT unrestricted forbidden orders or the canonical prize theorem.

## 1. Nonnegative matrix and spectral centering

For d>4, local codegree capacity gives deg(v)(d-1)<=N-1 and hence deg(v) in {d,d+1}. Set u_v=deg(v)-d, alpha=mean u_v, B=dI-A², Q=J+B. Off-diagonal entries of Q are 0 or 1 by C4-freeness, and diagonal entries are 1-u_v. Thus Q is symmetric and entrywise nonnegative. Its row sum at v equals N+d-d²-d*u_v-(Au)_v, at most N+d-d²<=2d. Hence ||Q||op<=2d.

The two finite graph signs are tr(Q³)>=0 and tr(A Q³)>=0, by the entrywise expansions of the traces as sums of products of nonnegative entries. These signs do not assume regularity or commutation with J.

On the orthogonal complement of the all-ones vector, the Rayleigh quotient of A²=dI+J-Q is at most 3d. By min-max the second largest eigenvalue of A² is at most 3d. The largest adjacency eigenvalue lambda is at least d and is therefore the unique absolute principal mode when d>3. Every nonprincipal x satisfies |x|<=sqrt(3d). Let P be the rank-one orthogonal principal projector, and C=B-(d-lambda²)P. Then C has nonprincipal eigenvalues d-x², with a zero on the principal space, and ||C||op<=2d. The difference Q-C=J+(d-lambda²)P has rank at most two and norm at most 4d.

For arbitrary matrices X,Y, X³-Y³=(X-Y)X²+Y(X-Y)X+Y²(X-Y). Each summand has rank at most rank(X-Y). Using |tr K|<=rank(K)||K||op (e.g. via singular values) gives

    |tr Q³ - sum_nonprincipal (d-x²)³| <= 96d³.                 (1)

This rank-two argument is valid for irregular graphs as well. After division by N*h³ the error tends to zero. The exceptional r terms are bounded by r*(2d)³=o(N*h³), so they vanish in the same normalization.

## 2. Cubic moment forces equal shifts

Assume r=o(sqrt(d)). The previous pronic_bulk_pair.md proof gives t>=2, alpha->0, rho->1/[2(t-1)], and on a subsequence with fixed integer shifts z=h+a, w=-h+c-1, a+c=t+1,

    a>=c>=1, ap=cq=1/[8(t-1)], p,q>0.

Here p,q are the limiting multiplicity fractions of z,w, respectively; write U,V for those of h,-h-1. Pass to a further subsequence if necessary. Since all four roots divided by h tend to +1,-1,+1,-1, the trace of A, divided by N*h, gives U+p=V+q (the principal and exceptional contributions vanish). The four values of (d-x²)/h tend to 1,-1,1-2a,2c-1 respectively. Therefore (1) and tr Q³>=0 imply

    0 <= U-V+p(1-2a)³+q(2c-1)³
       = p[(1-2a)³-1]+q[(2c-1)³+1]
       = -(ap)(a-c)(8(a+c)-12).                                (2)

The last identity uses ap=cq. Since a,c>=1 and ap>0, (2) forces a<=c. In combination with the signed fifth-moment order a>=c, this gives a=c. Thus t=2a-1 is odd, a>=2, and p=q=1/[16a(a-1)]. In particular all unequal shifts, including t=2, are impossible. The argument is independent of the previous induced-edge capacity restriction.

## 3. Mixed closed-leave cube bounds the balanced shift

For alpha->0 we can make the principal correction precise even in an irregular graph. Write e=1/sqrt(N) times the all-ones vector. Since u is binary,

    ||(A-dI)e||² = alpha.

Expansion in the orthogonal eigenbasis, using |x|<=sqrt(3d) for each nonprincipal eigenvalue, shows ||(I-P)e||=O(sqrt(alpha)/d), and the principal coefficient shows lambda=d+o(1). Choose a unit principal eigenvector with nonnegative inner product with e. The difference of the two rank-one projections ee^T and P has norm O(||(I-P)e||), by the elementary difference-of-outer-products bound. It follows that

    ||J-NP||op = O(d*sqrt(alpha))=o(d).

Put Q_*=C+(N+d-lambda²)P. Then Q-Q_*=J-NP has rank at most two and norm o(d); both Q and Q_* have norm O(d). Since ||A||op<=d+1, the same telescoping and rank trace inequality as above yield

    tr(A Q³) = tr(A Q_*³)+o(d⁴)
             = lambda*(N+d-lambda²)³
               + sum_nonprincipal x*(d-x²)³ + o(d⁴).           (3)

This centering does not interchange A and J. The principal term divided by N*d² tends to 27/8 because (N+d-lambda²)/d->3/2 and lambda/d->1. The r exceptional terms are O(r*d^(7/2))=o(d⁴). For the four fixed balanced shifts, the two bulk terms divided by d² tend to +1, and both shifted terms tend to -(2a-1)³. Their limiting combined mass is 2p=1/[8a(a-1)]. Thus from tr(AQ³)>=0 and (3),

    0 <= 27/8 + (1-2p) - 2p(2a-1)³
       = 39/8 - a - 1/[4(a-1)].

For a>=5 this is strictly negative. Hence a=2,3,4, and t=3,5,7. The limits for these three profiles are 21/8, 7/4, 19/24 respectively, strictly positive, so the present test does not reject them.

## 4. Verification and limitations

The exact finite audit checks both expanded trace ledgers, actual consecutive-degree graph controls, and the scalar identities with exact rational arithmetic. Positive controls include the actual irregular nearest-band graph Iu?gqWcCg with tr Q³=56 and tr(AQ³)=56. Among 20,099 arithmetic profiles t=2 through 200, 10,000 fail the prior signed order, 10,000 fail (2), 96 fail (3), and exactly three survive. These are scalar necessary profiles, not graph realizations. The audit's rank-two correction tests are algebraic identities, not a numerical verification of the true Perron spectral projection. The general asymptotic centering arguments are mathematical; only the separately checked auxiliary Lean statements are to be counted as formalized. No general unrestricted Ramsey result, root proof, or external novelty claim.
