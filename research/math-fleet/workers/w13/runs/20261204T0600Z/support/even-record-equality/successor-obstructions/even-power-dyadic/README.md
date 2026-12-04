# Even-exponent record obstruction: elementary dyadic family and two-sided extension

Scope: delegated w13 successor-obstructions support only. Whole root open. Parent f2b4f68e672787cd9474ecaaf8feb053603e237f. The prior power-successor result treats odd exponents; this extends it to even exponents, including an elementary proof for dyadic exponents which does not rely on primitive-divisor existence. No claim transfer, no upstream submission. The new Lean source is an uncompiled draft of the elementary coprimality and divisor-count transfer components, not a proof of the complete theorem.

## 1. Elementary uniform predecessor obstruction

Let p be an odd prime, a>=1, u odd positive, h>=1, e=2^h*u, x=p^u, r=2^a*p^e, T=(a+1)*(e+1)=tau(r), n=r+T-2. Then m=r-2^a>0 and

    tau(m) >= (a+h+3)*2^(h-1).
    If x>=5, tau(m) >= (a+h+3)*2^h.

Proof: x^(2^h)-1=(x-1)(x+1) times the product of x^(2^i)+1 for 1<=i<h. Since x is odd, x-1 and x+1 supply at least three factors of two in total. Each later factor has exactly one factor of two: every odd square is 1 mod 8. Thus 2^(a+h+2) divides m. For each i>=1, the odd part of x^(2^i)+1 is >1. The odd parts are pairwise coprime: if an odd prime q divides the i-th plus factor and j>i, then x^(2^i)=-1 mod q, so x^(2^j)=1 mod q, and q cannot also divide the j-th factor. The odd parts of x-1 and x+1 are coprime (their difference is 2), and neither has a common odd prime with any later factor (x^2=1 mod q). If x>=5, at least one of x-1 and x+1 has an odd prime factor: otherwise they would be two distinct powers of two differing by two, necessarily 2 and 4, which gives x=3. Hence m has at least h-1 distinct odd prime factors, or at least h when x>=5. For each chosen subset of these primes and each exponent of 2 from 0 through a+h+2, the resulting product is a distinct divisor of m by unique factorization. This proves both bounds.

If either bound is >=T+2^a, then m+tau(m)>=r+T and r is NOT a strict record. A strict inequality gives an actual failure of the intended endpoint, even without assuming r is a strict record. This is a true divisor-count obstruction, not a paired smooth-divisor approximation.

In particular, for **every a>=1, p odd prime and h>=a+1**, the pure dyadic exponent e=2^h is incompatible with strictness. Indeed the first lower bound minus T is

    ((h-a+1)*2^(h-1))-(a+1) >= 2^h-(a+1) >= 2^a

because 2^a>=a+1. For p>=5 and a>=5 the stronger bound excludes every h>=a-2, since (h+2)*2^h >= a*2^(a-2) >= 2^a+a+1. The last inequality follows from 2^(a-2)>=a+1 (induction starting at a=5) and a-4>=1. For any fixed odd u the weaker bound also excludes h>=2*(a+1)*u-a-1: its coefficient of 2^h exceeds the coefficient (a+1)*u in T by at least 1, and h>=a+1. These statements are uniform in p and do not require any prime-distribution conjecture.

An explicitly wheel-compatible, nonvacuous family: a=17, p=196681 (prime by complete trial division), h=18+60t, t>=0. For t=0, e=262144, T=4718610, and W=360360 divides 2^a*p^e+T-2, as the exact modular replay verifies. This persists for all t because e=2^h is constant modulo 60060 along this progression (2^60=1 modulo 15015 and h>=2), the order of every unit modulo W divides 60, and W/gcd(W,18)=20020 divides 60060. Thus T and p^e mod W are unchanged. At t=0, the elementary lower bound is 9961472 > T+2^a=4849682; the strict inequality persists as h increases (the expression (h+2)*2^h-(a+1)-2^a is strictly increasing). All these exact wheel-compatible equality candidates fail the actual earlier score. The prime p is not assumed to vary. No giant integer needs to be expanded.

## 2. Full even-exponent primitive-divisor transfer

The odd-exponent argument in ../power-successor/README.md does not give the following even-exponent bounds. For the same parameters,

    tau(r+2^a) >= (a+2)*2^tau(u)
    tau(r-2^a) >= (a+h+3)*2^(tau(e)-2).

For the successor, for each d|u, Bang-Zsigmondy gives a primitive prime at order 2^(h+1)*d in p^(2^(h+1)*d)-1. This order is >=4, p odd, so neither exceptional case applies. Each prime divides p^(2^h*d)+1 and hence p^e+1 (u/d odd). The primes are distinct and odd. Also v2(p^e+1)=1. Multiplying by 2^a gives the first divisor bound by distinct products.

For the predecessor, take primitive primes at each d|e with d>=3; there are exactly tau(e)-2 of these since e even. All are distinct and odd, and divide p^e-1. The elementary factorization in section 1 gives v2(p^e-1)>=h+2. This proves the second bound. Bang-Zsigmondy is an ordinary mathematical input (reference: https://mathworld.wolfram.com/ZsigmondyTheorem.html); it is not silently made an axiom in Lean.

Consequently if 2^a<T-2 and (a+2)*2^tau(u)>T-2^a, the successor lies strictly before n and overtakes the score r+T=n+2. If (a+h+3)*2^(tau(e)-2)>=T+2^a, the predecessor precludes strictness. These bounds include actual divisor information outside the fixed modulus.

Exact example: a=5, e=3002994=2*3^5*37*167, u=e/2, p=4324321 prime. T=18017970, tau(u)=24, tau(e)=48; n=32*p^e+T-2 is a multiple of W. Successor lower bound 117440512 > T-32, predecessor lower bound 633318697598976 > T+32. These are exact symbolic exclusions, not factorization estimates for the enormous p^e±1.

## 3. Any fixed paired modulus misses some of these actual even-exponent failures

Fix any positive multiple L of W. Set M=L/gcd(6,L), which is divisible by 4. Choose e0>0 congruent to -6 mod M, hence e0=2 mod4. Let A=1+M, B=1+2M and e_t=e0*(A*B)^t. These are positive even exponents with v2(e_t)=1 and e_t=-6 mod M. A and B are odd, >1, coprime, so tau(e_t/2)>=(t+1)^2. Choose an odd prime p=1 mod L by Dirichlet. For a=5, r=32*p^e_t has exact tau(r)=6(e_t+1), and n=r+tau(r)-2 is divisible by L because n=6(e_t+6) mod L. The lower bound 7*2^tau(e_t/2) eventually exceeds 6(e_t+1)-32, and the predecessor bound eventually exceeds 6(e_t+1)+32, since their log grows at least quadratically in t while log e_t grows linearly. Every such large t has both actual failures. Meanwhile all paired-divisor tests using L pass at every shift, since gcd(n-j,L)|j and 2*tau(j)<=j+2 (the established fixed-modulus inequality). Thus even-exponent (odd 2-adic record exponent) equality classes also evade every fixed-modulus proxy. This extends, rather than repeats, the odd-exponent construction.

## 4. Verification boundary and continuation

Python exact trial-division replay checks the displayed numbers, 100 members of the dyadic progression, 144 direct dyadic divisor lower bounds, 60 pairwise coprimality tests, and 90 direct general even-exponent bounds. Independent JS replay checks exact examples and progression with BigInt modular exponentiation and independent divisor-pair enumeration for exponent counts. These are tests of arithmetic, not proofs of the infinite assertions; the universal ordinary proofs are above. The new Lean draft avoids Zsigmondy and contains only the modular disjointness lemma, a weighted divisor lower-bound lemma from an exact odd factor and a prime-count assumption, and the score transfer; no full elementary dyadic proof is claimed checked. The pending gap-eight, odd-power and successor modules remain uncompiled. Local lean/lake/elan absent; git network checkout failed DNS. Existing canonical-guard CI run 47282635380 succeeded; no push-triggered workflow on c313605fbd6a5717d7441e42184fd19d081d287b or f2b4f68e672787cd9474ecaaf8feb053603e237f. Current public site still lists root open with two agents; private authenticated heartbeat/team notes inaccessible. The parent run is still registered although its registry lease is expired; no claim mutation or impersonation was made from this support run. No new upstream target or PR.

Residual: neither theorem bounds arbitrary linear-cofactor r or r with many unrelated prime factors; no global strict-record criterion yet. Next: formalize elementary dyadic factors via ZMod coprimality, count odd prime factors from pairwise-coprime odd parts and then compose the bound; or develop independent control for the linear-cofactor branch. Do not repeat these arithmetic checks or the old scans.
