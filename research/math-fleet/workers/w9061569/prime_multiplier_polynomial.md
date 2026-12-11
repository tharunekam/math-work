# Prime-order multiplier line counts and the linear stabilizer obstruction

W9061569 G23, following the verified hollow Fourier theorem at 7da68991e754cd8135f37dbae76b613cbc7e1088. This extends the result from a trivial multiplier stabilizer to almost all prime orders for the entire regular circulant-leave class. It does not exclude noncirculant leaves or irregular graphs. Preserve W103's rounded-cut attribution and independent support-lane ownership.

## 1. Exact line-count reconstruction

Let p be an odd prime, and let a simple k-regular C4-free graph on Z/p have adjacency A and a symmetric circulant leave L, generator set D=-D subset F_p^*. Then P=A^2=(k-1)I+J-L is circulant. Let H={s in F_p^*:sD=D}, a multiplicative subgroup containing +/-1, h=|H|. The prime-order cyclotomic argument of fourier_hollow_rigidity.md proves that for nonzero Fourier indices i,j, the equality lambda_i=lambda_j holds exactly when j/i belongs to H. (Equality of sums of powers of a primitive p-th root forces equality of the zero-constant-coefficient polynomial, by irreducibility of Phi_p over Q.) Regularity and symmetry give C[0,0]=k, C[0,j]=C[j,0]=0 for j!=0, where C is the Fourier matrix of A. Commutation with P implies C[i,j]=0 unless i=j=0 or j=s i for some s in H.

For each s in H, define the actual integer line count

    c_s(t)=sum_(y in F_p) A[t+s y,y].

These are nonnegative integers at most p, and sum_t c_s(t)=pk. Inverting the Fourier transform, then summing over y on the line x-sy=t, gives

    c_s(t)=sum_i C[i,s i] zeta^(it).

The only overlap of the spectral slope lines is the constant term C[0,0]=k. Therefore the exact reconstruction identity is

    p A[x,y]=sum_(s in H) c_s(x-sy)-(h-1)k.       (1)

This uses actual adjacency, not an arbitrary relaxation. It is a finite field geometry identity for real/integer matrix entries; the Fourier computation itself is over C.

## 2. A direct quadratic bound from hollowness and reciprocal slopes

Since A has zero diagonal, c_1(0)=0. Equation (1) at x=y gives

    sum_(s != 1) c_s((1-s)x)=(h-1)k.

Transposition of A sends a slope-s line to a slope-s^(-1) line, with intercept -s^(-1)t. Thus at the diagonal point x,

    c_s((1-s)x)=c_(s^(-1))((1-s^(-1))x).

For s other than +/-1 the two slopes are distinct. Hence every c_s(t) is at most (h-1)k/2 for s not +/-1, while c_-1(t)<=(h-1)k. At an edge, (1) yields

    c_1(x-y) >= p-(h-1)(h-2)k/2.                 (2)

Every nonempty translation line has this lower bound. If k>=4 there are two occupied translation differences a,b with a!=+/-b (take four distinct neighbors of one vertex). For any x the vertices x,x+a,x+a+b,x+b are distinct. The four required edges are translations of two occupied a-lines and two occupied b-lines. If no such four-cycle exists, their four missing-edge sets cover the p possible x. Thus

    p <= 2(p-c_1(a))+2(p-c_1(b)) <= 2(h-1)(h-2)k.

This independently excludes H of order 4 for p>12k, and order 6 for p>40k. The set-cover auxiliary module PrimeMultiplierLines.lean verifies the local arithmetic and finite-cover part.

## 3. Stronger linear bound: line counts are low-degree polynomial functions mod p

Reduce (1) modulo p. Let f_s(T) be the unique polynomial over F_p of degree <=p-1 representing c_s modulo p on F_p (interpolation). Then

    sum_s f_s(X-sY)=(h-1)k                           (3)

as a polynomial identity: the difference vanishes on F_p^2 and has degree less than p in each variable; apply the ordinary root bound in each variable successively.

Write a_(s,d) for the coefficient of degree d in f_s. For each d>=h-1, d<=p-1, the homogeneous degree-d part of (3) vanishes. Taking coefficients of X^(d-j)Y^j for j=0,...,h-1 gives

    sum_s a_(s,d)(-s)^j=0

because each binomial(d,j) is nonzero mod p. The Vandermonde matrix on the h distinct slopes is nonsingular. Consequently all a_(s,d)=0 for d>=h-1. We have proved the exact degree restriction

    deg(f_s)<=h-2 for every s.                         (4)

If f_s is nonconstant of degree d>0, any residue value has at most d preimages. In particular every actual nonnegative integer value of c_s occurs at most d times (values 0 and p have the same residue, which does not weaken this bound). Sort the p counts as v_0<=...<=v_(p-1). Then v_i>=floor(i/d). With p=d q+r, 0<=r<d,

    pk=sum v_i >= d q(q-1)/2+r q
              >= p(p-d)/(2d).

For the second inequality, multiplying by 2d leaves the exact nonnegative difference r(d-r). Therefore any nonconstant f_s forces

    p <= d(2k+1) <= (h-2)(2k+1).                     (5)

Suppose instead p>(h-2)(2k+1). Every f_s is constant. For s!=1 each line contains one diagonal point, so c_s(t)<=p-1 and constant modulo p implies constant as an integer. Its sum pk forces c_s(t)=k. Substituting in (1) gives p A[x,y]=c_1(x-y), i.e. A is circulant. Any simple undirected circulant graph of odd order and k>=4 contains the additive four-cycle described above. This proves the stronger necessary condition, for actual regular C4-free graphs with a prime-order circulant leave,

    p <= (h-2)(2k+1),  equivalently h >= 2+p/(2k+1). (6)

No use of the asymptotic spectral distribution or a prescribed real Gram relaxation occurs in (6). It strengthens the quadratic bound and is independent of the prior exceptional-frequency count: for H of order >2 all nonzero Fourier frequencies are exceptional, so that previous bound is vacuous, whereas (6) forces h asymptotically at least k/2.

## 4. Consequence at the exact Ramsey scale: almost all prime orders exclude every circulant leave

Fix a nonnegative integer offset c. For sufficiently large prime p let k be the largest even integer with (k+c+1)^2<=p. Then p<(k+c+3)^2, and the leave degree is r=p-1-k(k-1). A realizable circulant leave would have h dividing p-1 and r, since multiplication by H acts freely on F_p^*. Hence

    h | gcd(p-1,k(k-1)).

Condition (6) forces h>k/3 (indeed h>=2+k^2/(2k+1)). In addition the number of H-orbits in D, r/h, is at most 4c+14 for sufficiently large k: r<(2c+7)k+(c+3)^2-1, whereas h>=2+p/(2k+1) and p>=k^2. The resulting bound on r/h is 4c+14+O_c(1/k); use integrality.

The large-divisor condition is sparse. For each even k, the exact allowed interval for p has length 4(k+c+2). For each divisor h>k/3 of k(k-1), there are at most 1+4(k+c+2)/h=O_c(1) integers p in that interval congruent to 1 mod h. The number of divisors tau(k(k-1))=O_epsilon(k^(2 epsilon)) for every epsilon>0 by the elementary divisor bound. For completeness, tau(m)=O_epsilon(m^epsilon) follows from (a+1)<=q^(epsilon a) for all exponents a>=1 when prime q is sufficiently large, and bounding the finite product of suprema (a+1)/q^(epsilon a) for the remaining primes. Summing over k<=sqrt(X) gives

    # {prime p<=X admitting any such regular graph with circulant leave}
         = O_(c,epsilon)(X^(1/2+epsilon)).

For any fixed epsilon<1/2 this is o(pi(X)), by the prime number theorem or Chebyshev's lower bound. Thus for each fixed c, a relative density-one set of prime orders in the exact band excludes the ENTIRE regular circulant-leave class, not just generic or prescribed circulants. This is not universal forbidden orders for the actual Ramsey root: noncirculant leaves and irregular graphs remain unrestricted.

## 5. Scalable prescribed controls with nontrivial stabilizer

For illustration beyond the inverse-pair-separated class, take sufficiently large primes p congruent to 1 mod4, k the largest multiple of four satisfying (k+c+1)^2<=p, and r=p-1-k(k-1). Then r is divisible by 4 and p<(k+c+5)^2. This wider interval still meets the same lower Ramsey threshold; no claim that every p is in the narrower exact H2 band for this c. Choose r/4 orbits of the order-four subgroup H0 of F_p^*. The quotient action is regular, so the same elementary subset-stabilizer bound as in fourier_hollow_rigidity.md shows that the random union has stabilizer exactly H0 with probability tending to one. Each orbit contributes a sum of four unit complex roots, real in [-4,4], since -1 is in H0. The sampled-sum expectation at each nonprincipal frequency is -r/(p-1). Conditional increments are bounded by 8; Azuma-Hoeffding gives failure probability at most 2p exp(-k^2/(512(r/4))) for deviation k/2 at some frequency. It tends to zero for fixed c. Thus there exist prescribed leaves with exact order-four stabilizer, positive definite P, square determinant, all signed rounded norm tests (earlier sufficient spectral criterion), and hollow marked F2 square roots. Their real nonprincipal eigenspaces all have multiplicity four, so inverse-pair separation fails and the earlier exceptional-frequency bound passes. New (6) excludes actual graphs as soon as p>2(2k+1). This is a separate scalable prescribed family, with the stated wider band, not a proof of existence of its binary Gram factor.

## 6. Scope and verification

The Vandermonde, interpolation, Fourier reconstruction and graph-level argument are mathematical proofs. The two accompanying Lean modules formalize reciprocal capacity, the finite cover, exact sorted multiplicity arithmetic, and the resulting linear and divisor bounds. The independent integer audit exercises actual Cayley matrices (including C4-free degree-two controls), binary symmetric carry matrices with diagonal loops (nonconstant line polynomials), exact finite residue arithmetic and the prime-order divisor screen. No numerical FFT, asymptotic computation, or root publication is claimed. Strict kernel receipts must be inspected before any declaration is described as verified.
