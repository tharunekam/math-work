# Common factors between an exceptional shift and its period

Use the notation of PolynomialPeriodAudit.md. For every nonzero integer polynomial F of degree r<b, define G=gcd(P,F(−c)). Then

    G^(b−r) divides ∏_{y∈U, F(y)≠0} |F(y)|.

To prove the claim, fix p^e exactly dividing G. Some d∈D is divisible by p^e, because P is the least common multiple of D. At each of the at least b hits y of this row, y≡−c modulo p^e. Since p^e divides F(−c), it divides F(y). At most r of these values are zero. The valuation of the nonzero product at p is at least e(b−r). Taking every prime divisor of G proves the assertion.

Put B=ceil(H/2). For every integer t and every b>1, choose F(Y)=Y+t. The preceding assertion gives

    gcd(P,c−t) ≤ (B+|t|)^((s−1)/(b−1)).

More generally any nonconstant F of degree r<b satisfies

    log gcd(P,F(−c)) ≤ (s−1)/(b−r) · log(max(1,max_{window y}|F(y)|)).

If H=n ceil(n^ε), θ>0 fixed and log P≥θn, then taking t=0 and s≤n yields

    log gcd(P,c)/log P ≪_(ε,θ) n^(−ε) log n.

Hence the additive order P/gcd(P,c) is P^{1−o(1)} along any such sequence of deficient intervals. This remains true for every polynomially bounded t after replacing c by c−t in the gcd. The hypothesis of such a deficient sequence is conditional. The calculation does not supply one.
