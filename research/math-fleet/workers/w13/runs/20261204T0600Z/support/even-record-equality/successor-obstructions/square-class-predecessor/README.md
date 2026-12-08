# Square-class predecessor: factor separation beyond the full adaptive gcd sieve

Isolated W13 support for registered W49 generation 4. The whole root remains UNSOLVED; no site or principal mutation and no submission. This distinct obligation attacks strict earlier comparisons for the general even square-class reduction, rather than adding another successor residue collision. It improves the previous 24-shift adaptive gcd limitation to every nonzero-offset shift for an explicit infinite family.

## 1. Fourfold rather than doubled divisor packing

Let tau count positive divisors. If m=u*v, gcd(u,v)=1, d|u, e|v, d^2<u and e^2<v, then paired divisors in each group give tau(u)>=2*tau(d), tau(v)>=2*tau(e). Multiplicativity, including gcd(d,e)=1, gives tau(m)>=4*tau(d*e). The two independent pairs are genuine distinct divisor products; this is not double counting the same complement.

Now let r=q*s^2, q prime, s positive even, k=tau(r)-2, n=r+k. At the earlier shift j=k+q, n-j=q*(s-1)*(s+1). Because s is even, gcd(s-1,s+1)=1. Group q with whichever factor it divides; if it divides neither, group it with either. This gives coprime u,v each >=s-1. For every D|n-j with D^2<s-1, use prime factorization to split D=d*e across these groups (equivalently d=gcd(D,u), e=D/d). The size conditions follow since d,e<=D. Thus tau(n-j)>=4*tau(D). Whenever 4*tau(D)>j+2, there is a genuine earlier score >n+2, so r is not a strict record and n is not Good. Equality 4*tau(D)=j+2 is also sufficient to refute strict-record status, but not endpoint goodness. This works for every such r, without common-exponent assumptions, bounds on primes shared with r, or primality of either shifted factor. The condition D^2<s-1 is sufficient, not necessary.

## 2. Exact family, with every nonzero-offset adaptive gcd test passing

Take A=147200=23*80^2=2^8*5^2*23. For every sufficiently large prime p in the reduced class below, r=A*p^2, tau(r)=9*3*2*3=162, k=160, n=r+160, q=23, s=80*p and j=183. The sole odd prime exponent in r is that of 23, equal to one; 4|r. The obstruction is an earlier score, not a successor. In particular it refutes the possibility that these exact equality indices are the preceding strict record.

Base modulus M0=22544121600=2^8*3^2*5^2*7*11*13*17*23, p=10900159 mod M0. Add four distinct primes 83003,83009,83023,83047 and impose 80*p=1 mod each. CRT gives

    M=1070963477844513815693670739200
    p0=888944045915625333958418183359
    N=479272857033372769507902521760
    D=3277860245895384687903=69*83003*83009*83023*83047.

For p=p0 mod M, n=N mod M. This has W|n, n=14 mod17, n=32 mod64. gcd(p0,M)=1; Dirichlet therefore supplies arbitrarily large prime p in the class. D=gcd(N-183,M), tau(D)=64. Choose 80*p-1>D^2 and p>248832. Section 1 yields tau(n-183)>=256>185. In this family there is also a direct explicit split: 3|s+1, 23 does not divide s-1 (s=12 mod23), and all four added primes divide s-1; hence u=s-1, v=23*(s+1), d=product of the four added primes, e=69. They meet all fourfold hypotheses. This is an actual score violation n-183+tau(n-183)>=n+73. It does not use any conjecture about the prime tuple near n.

Every fixed-M paired test passes: 2*tau(gcd(N-h,M))<=h+2 for h>=1. Since tau(M)=41472, the finite test through 82944 suffices. Both independent replays check all 82944 cases, with equality only at h=2,4,6,10,14, all strictly below k=160. Thus even the earlier strictness test (requiring the paired lower bound <h+2 for h>k) passes. The new primes exceed 82944 and hit only h=183 in the checked range; this shows why the added factors remain invisible to the doubled count there (128<185).

The stronger known-divisor test uses L_h=lcm(gcd(n-h,M),gcd(r,|k-h|)) for h != k. For any h with p not dividing |k-h|, gcd(r,|k-h|) divides A, which divides M; since it also divides n-h, L_h=gcd(n-h,M). Otherwise |k-h|>=p, and since p>k and h>0 this forces h>=k+p. In that case L_h divides M*p^2, tau(L_h)<=3*tau(M), so 2*tau(L_h)<=248832<p<h+2; it is even strictly below h+2. Thus ALL positive shifts other than the zero offset pass the stronger adaptive paired-divisor test, with no earlier ties. At h=k the exact equality is known, tau(r)=162=k+2; doubling the whole r would be invalid because r^2>r. These conclusions include all h<n, not merely the first 24; no assertion is made about other adaptive tests using unknown primes or actual full valuations. The fixed modulus M is part of the construction, not a theorem about every prescribed modulus. The root remains open.

## 3. Explicit exact seed and independent replays

The prime p=134304597402943304428345281065630910407359 is p0+125405394470*M. Its prime certificate is a recursive full factorization of p-1 with a Lucas witness at each of 10 internal nodes: a^(m-1)=1 mod m and gcd(a^((m-1)/q)-1,m)=1 for every prime q|m-1; the leaves below 100000 are certified by complete trial division. This proves primality by the order criterion, not a probable-prime test. All congruences and the strict size inequality are verified. Python uses CRT inverses and gcd factorization; Node uses incremental CRT and direct clipped valuation loops. Both independently check certificate witnesses with exact integers and return byte-identical JSON. No scan of previously completed low ranges.

## 4. Formal status

SquareClassPredecessor.lean is an uncompiled standalone draft using the previously verified pairing argument, exact coprime divisor multiplication, difference-of-squares arithmetic, predecessor score bridge and CRT numerical witness. It does not yet integrate the general splitting lemma, Dirichlet, finite sieve census or prime certificate into Lean. Local lake env lean failed (exit 127, executable missing), direct git DNS failed; no kernel verdict, no authorized principal workflow change. Pending owner-scoped pinned CI. The earlier canonical guard CI success only covers its own source, not this file. No subagent tool is available; the independent replays verify arithmetic and the handwritten proof is explicit. Next: exploit factor separation for arbitrary offsets and actual exceptional candidates, or compile outstanding drafts in an authorized environment. No partial root filing.
