# Sharp two-private-prime denominator secant theorem

Companion to RATIONAL-TRANSLATE-TILES.md. Research only. The exact divisor D=q/gcd(q,lcm(r,s)^2) in the arbitrary rational two-coordinate theorem can be attained as the actual squared secant length, even with two disjoint competing denominator classes. This rules out a blanket improvement replacing the squared overlap by a first power in that theorem.

Take distinct split odd primes p,l, Gaussian primes pi,lambda of norms p,l, and integers e>2f>=2. Let

    q=(p*l)^e, r=p^f, s=l^f,
    d=pi^(e-2f) lambda^(e-2f), G=pi^e lambda^e.

Choose a rational integer C≡1 mod p^(2e), C≡0 mod l^(2e), by CRT. Put t=G²+q d C, and

    z = t/(pi^(2e-2f) lambda^(2e)),
    z' = (t-q d)/(pi^(2e) lambda^(2e-2f)).

Both quotients are Gaussian integers: G² has both full oriented powers, q d has the smaller powers 2e-2f, and C supplies the remaining lambda powers whereas C-1 supplies the remaining pi powers. At the conjugate Gaussian primes bar(pi),bar(lambda), t and t-q d are units because G² is a unit there and the other summand is divisible by q. Thus the common reduced rational denominator of t/q is exactly q, of z/r exactly r, and of d+z'/s exactly s; no rational-prime cancellation is possible in any of these denominators.

Use integer pins a0=0, a1=d, and rational targets b0=t/q, b1=z/r, b2=d+z'/s. Direct multiplicativity of the Gaussian norm gives

    N(a0-b0)=N(z)/r²=N(a0-b1),
    N(a1-b0)=N(z')/s²=N(a1-b2).

These are attained squared-distance equalities, not necessary residue conditions. Moreover

    N(a1-a0)=(p*l)^(e-2f)=q/gcd(q,lcm(r,s)^2).

Add a third pin i, distinct because N(d)>1. This gives disjoint balanced three-point colors, as all three rational denominators are distinct and >1. It is a sharp local obstruction witness, not a scalable balanced small-palette result. For f fixed and comparably sized p,l, the q/H^4 bound from the main theorem is within a bounded factor of equality. The exact D formula is sharp without any comparability hypothesis. The examples can have very large height and are not asserted subperiod.

Exact JS stress: 15 such sharp cases, five neighboring split-prime pairs and exponents (e,f)=(3,1),(4,1),(5,2). Each has precisely 7 distinct labels among all 9 edges, and neither shared label is integral. For p=5,l=13,e=3,f=1 the denominators are 274625,5,13 and the squared secant is 65. A separate Python Fraction replay reconstructs all 15 cases, reduced denominators, full palettes, both shared labels, and the exact secant divisor. Its source SHA256 is 82566329c124bb9889b7983fa52724404c3da6133276510ad556d49711846ee1 and emitted JSON SHA256 is ae46ef5782f4001b8cfb54245d4951e35e418a8aebdbf82ab205aa27ea1098b0.

The JS source additionally generates eight 81+81 complete arbitrary rational masks with overlapping denominator powers, multiple shells and primitive random-like numerators. Across all 23 configurations it enumerates 52623 actual mixed edges, 3173 actual cross-class collision secant divisibility checks (1538 nontrivial D>1, 1049 sharp), and 762 eligible edges. The eight general stress cases are not independently replayed. No optimum asserted; these were discretionary bounded stress parameters. The separate implementation and proof review are same-worker, not independent external review.

Source readback: tile replay Git blob b7207891df15fa24f99eaf232989999f2766f641 was confirmed to equal the locally executed Python source. All tile configurations have min and max pinned counts equal to n. There is no improvement to the root asymptotic or the epsilon/H criterion; the next useful avenue is deliberately overlapping denominator classes and many shared actual labels across many pins, avoiding both the secant budget and the exact private-class translate lower bound. Foreground generation 151 owns the aggregate checker; new five elementary Lean interfaces have not been compiled. No root publication.
