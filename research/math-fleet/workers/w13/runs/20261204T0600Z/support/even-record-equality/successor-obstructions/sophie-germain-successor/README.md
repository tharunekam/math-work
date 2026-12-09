# Sophie Germain actual successor obstruction (isolated W13 support)

Root Erdos647.erdos_647 remains UNSOLVED. This is the next distinct mathematical task under the existing registered W49 generation 4, not a transfer of its claim. The previous square-class predecessor used r-q; the present result addresses a genuine successor r+q, which occurs before n.

## General theorem

Write tau for the number of positive divisors. Suppose q is prime, u>=1, r=4*q*u^4, k=tau(r)-2 and n=r+k. Assume q<k, and set j=k-q>0. The actual successor m=r+q=n-j factors as q*A*B, where A=2*u^2-2*u+1 and B=2*u^2+2*u+1. Indeed A*B=4*u^4+1. Both factors are odd, and a common prime of A,B divides B-A=4*u. Such a prime is odd, hence divides u, impossible because A and B are 1 mod every prime dividing u. Thus gcd(A,B)=1. Group q with whichever factor it divides, or either factor if it divides neither. This gives two coprime groups U,V, each >=A. For every D|m with D^2<A, split D=d*e across U,V by prime factorization. Since d^2<U and e^2<V, divisors of d and their complements within U, and divisors of e and their complements within V, yield tau(U)>=2*tau(d), tau(V)>=2*tau(e). Coprime multiplication gives tau(m)>=4*tau(D). If 4*tau(D)>j+2, then m+tau(m)>n+2=r+tau(r); in particular n is not Good and, if r was the preceding strict record, the next strict record occurs no later than r+q<n. No assumption about primality of A or B. This is an actual successor theorem under a special fourth-power structure; it does not cover arbitrary square-class r.

## Infinite exact family

For prime p sufficiently large, take r=4*83*(19*p)^4, tau(r)=3*2*5*5=150, k=148, n=r+148. The only odd prime exponent of r is v_83(r)=1. In particular 4|r. Let

    M=14249952072804127680 = 2^6*3^2*5*7*11*13*17*19^4*83*26881
    p0=10671263697533255041
    N=11600312724381981600
    D=2465390915 = 5*13*17*83*26881.

For p=p0 mod M, gcd(p0,M)=1, so Dirichlet gives arbitrarily large primes p. The polynomial gives n=N mod M, N=0 mod 360360, N=14 mod17 and N=32 mod64. D=gcd(N-65,M) divides n-65 and tau(D)=32. Choose p>D (so A>D^2, p>134400 and p>148). The general theorem with q=83, j=65 gives tau(n-65)>=128>67. In particular the actual score is at least n+63, exceeding the permitted score by 61. There is an explicit uniform split: for u=19*p, 145022995 divides 83*A, 17 divides B, 83 does not divide B. These congruences are checked at p0 and lift since all moduli divide M. Thus U=83*A, V=B, d=145022995, e=17. No density estimate or conditional prime tuple is used.

## Exact all-shift limitation

Let T=tau(M)=13440. Python independently calculates 2*tau(gcd(N-h,M)) for all 1<=h<=2*T by gcd then factoring; Node independently counts clipped valuations of N-h directly. All 26880 pass the bound <=h+2, with ties only at 2,4,6,14, below k. All larger h are automatic since 2*tau(gcd)<=2*T<h+2. The chosen modulus is part of the construction, not an assertion for every modulus.

For the adaptive known-divisor test L_h=lcm(gcd(n-h,M),gcd(r,|k-h|)) at h!=k, write r=A0*p^4 with A0=4*83*19^4 dividing M. If p does not divide |k-h|, then gcd(r,|k-h|) divides A0 and n-h, so L_h=gcd(n-h,M). If p divides the nonzero offset, p>k implies h>=k+p. Here L_h divides M*p^4, so 2*tau(L_h)<=10*T=134400<p<h+2. Thus every positive nonzero-offset adaptive test passes, including all h<n, and there are no false earlier ties at h>k. At h=k the actual attainment tau(r)=150 is known; doubling the divisor count of r is not valid there. This shows exactly the limitation of this specified adaptive gcd sieve. The successor factorization sees a violation that the paired bound at h=65 misses (64<=67). This does not claim survival of adaptive tests incorporating other factorization information.

## Explicit seed and verification

p=281420353080811680961=p0+19*M. Complete recursive Lucas order certificates for p and 3871629001 are in both replay outputs; smaller factors are trial-divided. The prime certificate is exact, not probable primality. Python 3.13.5 and Node v22.16.0 agree as parsed JSON on every result including the complete distribution and all tie shifts (different key order means byte strings differ). Both check the finite arithmetic. The handwritten general theorem uses the previously established pairing argument and elementary coprimality; no new kernel receipt.

The standalone Lean draft copies the pairing body, adds Sophie Germain arithmetic, a coprimality argument and the actual successor score bridge with explicit split hypotheses. It also contains numerical residue statements, but does not yet connect all CRT, divisor-count and Dirichlet parts in Lean. The draft was not compiled: local lake executable unavailable (127). Git checkout DNS resolution failed. Canonical guard CI run 47282635380 succeeded only for its original source; no new workflow dispatch was available. Current upstream main head observed 1e3011445e827f6c5a7ccd5c4529e8713e879481; current package pins not independently refreshed. Site public brief lists root open; authenticated claim not refreshed. No subagent tool; independent executable replays used. No upstream submission and no main STATE or registry mutation. Next: pinned owner-scoped kernel check of pending drafts and develop successor restrictions for general square-class r not of fourth-power shape; do not re-scan completed intervals.
