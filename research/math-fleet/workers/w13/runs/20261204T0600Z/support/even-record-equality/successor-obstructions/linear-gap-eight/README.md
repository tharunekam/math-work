# Gap eight: forced actual prime chain, and exact limits of local obstructions

Scope: isolated w13 support; root open; owner, site claim, and registries unchanged. Parent 08e0a1d26a284581e9c42f1e3134aa9aa99a2f7b. This is an ordinary mathematical proof, not yet a kernel-checked theorem. The prior 19 checked modules and even-record classification are not repeated.

## A. Unconditional necessary prime chain

Let W=360360, tau(x) the positive-divisor count, and ShiftPass(n) mean tau(n-j)<=j+2 for every 0<j<n. Assume W|n, n>82968, ShiftPass(n), and n=8 mod 16. The previously checked paired-divisor lemma is tau(m)>=2tau(d) when d|m and d^2<m.

If n=8 mod 32, then 32|(n-8), giving tau(n-8)>=12>10. Thus n=24 mod 32. If n=24 mod 64, then 64|(n-24) and 3|(n-24); hence 192|(n-24). This gives tau(n-24)>=28>26. Thus n=56 mod 64.

In particular 16|(n-8), 96|(n-24). Write p=(n-8)/16 and q=(n-24)/96. The threshold n>82968=288^2+24 also ensures every paired divisor inequality below is strict in size.

If 2|p, then 32|(n-8), contradiction as above. If 2|q, then 192|(n-24), contradiction as above. If 3|q, then 288|(n-24); tau(288)=18 gives at least 36 divisors, contradiction. Thus gcd(p,16)=gcd(q,96)=1. Both cofactors exceed 1, and multiplicativity gives 5tau(p)<=10 and 12tau(q)<=26; each cofactor is prime. In particular

    n=16p+8=96q+24,    p=6q+1,
    tau(n-8)=10,       tau(n-24)=24.

This is an unconditional restriction for every endpoint in the mod-16 branch, even if the first attaining record occurs earlier than n-8. The shift-8 score is n+2 and the shift-24 score is n. The already known strict-record tie test implies the preceding strict record gap is >=8. For residue 17=14 or 13 the prior ties force larger gaps, so gap 8 can occur only in the remaining compatible mod-17 branches. This extends the previous mod-16/mod-17 result with the actual additional prime q and a higher 2-adic restriction.

## B. Exact all-shift local limit for this linear-cofactor pattern

For each positive j write odd(j)=j/2^v2(j) and define

    d_j=2^v2(j+8) odd(j).

We prove 2tau(d_j)<=j+2 for ALL j, and 2tau(d_j)<=j+1 for j>8. If v2(j)<3 then v2(j+8)=v2(j), so d_j=j; if v2(j)>3 then v2(j+8)=3 and d_j|j. The familiar bound 2tau(j)<=j+2 (strict for j>6) follows by checking 1..6, bounding proper divisors of odd j by (j-1)/2, and for even j>=8 observing j/2-1 is not a divisor. In the remaining case j=8u with u odd, put h=v2(u+1)>=1. Then tau(d_j)=(h+4)tau(u). For u=1 the doubled count is 10; for u=3 it is 24, strictly less than 26. For u>=5 and h<=4, tau(u)<=(u-1)/2: the proper divisors are among 1,...,(u-1)/2 but 2 is absent, and u is the remaining divisor. Hence 2tau(d_j)<=8(u-1). For h>=5, u>=2^h-1 and (h+4)^2<=4(2^h-1). The last inequality holds at h=5 and propagates since (h+5)^2<=2(h+4)^2 and 2(2^h-1)<2^(h+1)-1. Pairing divisors gives tau(u)<=2sqrt(u). Therefore 2tau(d_j)<=4(h+4)sqrt(u)<=8u. This proves the stated uniform bounds.

Fix ANY positive test modulus L. Enlarge it to L'=2^B A with A odd, W|L', B>=6. Take n congruent to -8 modulo 2^B and to 0 modulo A. For all j<n the gcd(n-j,L') divides d_j, by comparing valuations. The same is true for gcd(n-j,L). Therefore every fixed-modulus paired-divisor test passes; at every earlier index j>8 it cannot even tie the score n+2. This is an all-shift theorem, not a sampled prefix.

Moreover n=16p+8 may be chosen with p actually prime: its constraints are p=-1 mod 2^(B-4) and p=-1/2 mod A, a reduced residue class modulo 2^(B-4)A. By Dirichlet there are infinitely many such primes. Then tau(n-8)=10 exactly. This proves the fixed-modulus obstruction for gap 8 with actual attainment, as distinct from mere residue compatibility.

A stronger exact failure family: choose an odd prime ell not dividing 6L', and impose p=1 mod ell as well. This remains a reduced CRT class; Dirichlet supplies infinitely many such p. Then q=(p-1)/6 is an integer divisible by ell. From n=-8 mod 64 and n=0 mod 9, q is odd and not divisible by 3 (p=3 mod 4 and p=4 mod 9). For p>6ell+1, q is composite, so tau(n-24)=12tau(q)>=36>26. Thus infinitely many exact gap-eight attaining indices that pass the chosen paired sieve at EVERY shift nevertheless fail the actual endpoint condition at shift 24, and are not strict records. This is not a full exclusion of the class; it is an unconditional limitation of any fixed-modulus test.

## C. Exact finite-prime-tuple admissibility (conditional actual prefix)

For an arbitrary FIXED J>=8 choose B>max_{1<=j<=J}v2(j+8), B>=6, and A divisible by the odd part of W and all odd primes <=J, each to an exponent greater than every v_l(j), j<=J. Use CRT to fix n=N+L't where N=-8 mod 2^B and N=0 mod A and L'=2^B A. Then the L'-smooth part of n-j is exactly d_j, because all its prime factors are included in L' and every specified valuation is strictly below the relevant modulus exponent. The J linear forms F_j(t)=(N-j)/d_j+(L'/d_j)t are integral, have positive slopes, and are primitive. For a prime dividing L', none vanishes modulo that prime, by exact valuation. For a prime not dividing L', each has exactly one zero modulo that prime and the union contains at most J residues; that prime exceeds J. Thus the tuple is admissible, and its distinct forms are not proportional (their constant/slope ratios are (N-j)/L').

Under Dickson's prime tuple conjecture for this fixed finite tuple, there are arbitrarily large n with every F_j(t) prime. Their divisor counts equal 2tau(d_j) by coprimality. Consequently all actual budgets through J pass, n-8 actually attains n+2, and every j with 8<j<=J has score strictly below n+2. This is a conditional finite-window strictness result, NOT a global strict record or a root witness. It does not invoke any uniformity in J or assume the conjecture is a theorem. The missing global step remains the simultaneous actual budgets at j>J. In particular the additional prime q of section A is compatible with this finite-prime-tuple abstraction, not a universal contradiction.

## D. Engineering

The standalone Lean draft copies the prior checked paired-divisor and prime-cofactor lemmas and adds the new necessary congruence and cofactor chain only. Sections B and C are ordinary proofs. Exact arithmetic replays test the finite numerical margins and local bound independently; their samples do not replace the proof. A local Lean/Lake binary was not available and git checkout failed DNS; this support-only path does not trigger the existing CI. Do not claim a formal verification or root solution. The next mathematical obligation is actual global tail control or another nonlocal obstruction; the finite-prefix admissibility above identifies a limit rather than resolving it.
