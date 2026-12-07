# A divisor-sensitive rational-window estimate

Fix a/b in (0,1) in lowest terms, not equal to the Euler ratio of a squarefree positive integer. Consider the independently marked primes p≤H with selection probability 1/p. For their product m, put φ(m)/m=c/d in lowest terms, q=P⁺(d), and t=d/q. Uniformly for 1≤T≤H^(1/11) and every ε>0,
    
    H Pr(|c/d−a/b|≤C/H, t≤T) ≪_{a,b,C,ε} H^(−1/3+ε) T^(11/3).

Consequently the short-cofactor sector has a power saving for every θ<1/11 at T=H^θ. The previous argument in rational-window-sharper-gcd.md yielded θ<1/15. This is an unconditional estimate for a rational window of the finite prefix. Under a finite positive ordinary derivative, the earlier full-to-prefix transfer implies that t>H^θ with conditional probability tending to one in every fixed positive-length rescaled interval about a/b. The derivative on the entire support remains open.

## Keeping the first common divisor

Write k=bc−atq, n=q−1, A=at, y=at+k, so An+y=bc. The preceding nonattainment argument excludes k=0 and y=0. We have |k|≪t, |y|≪t and q≫H |k|/t. Since gcd(c,t)=1, gcd(t,k)=gcd(t,b) divides b. In particular gcd(A,y)=gcd(at,k)≤ab.

The two-layer label weight bound established in rational-window-unbalanced-denominator.md gives w_m≪H J₀²J₁/(d³ log H). Here J₀=gcd(c,φ(d))≤φ(t)gcd(n,y) since gcd(c,n) divides gcd(bc,n). Also J₁≤tG(n) where G(n)=gcd(An+y,φ(n)). We therefore have
    
    w_m ≪ H gcd(n,y)² G(n)/(q³ log H).

For integers n coming from actual labels we can omit the previously identified resonances n=M p with AM+y=0. In fact M=−y/A=O(1) and p≫X≫H/t≫|y| in a dyad X≤n≤2X. Deleting q from m shows its residual reduced denominator contains p, since p∤bc and p|n. Deleting p as well gives the exact Euler ratio a/b, which contradicts nonattainment. The equality bc=AM(p−1) is used in the last step.

## Sieve on each progression h|n

Fix h| |y| and X≤n≤2X with h|n. Here h≪t≪X, so W=X/h tends to infinity uniformly. If G(n)≥X/B, then U=φ(n)/G(n)≤2B. Set Z=W^(1/3). Suppose n/h has a divisor e∈[Z,2Z²], and write n=hej. Since φ(he) divides φ(n), we must have φ(he)|U(Ahe j+y). Put g=gcd(U,φ(he)) and m₀=φ(he)/g. After dividing out the common factor, the congruence becomes Ahe j≡−y (mod m₀). If solvable, gcd(Ahe,m₀) divides gcd(Ahe,y)≤ab h gcd(e,y). Thus the number of possible j is

    ≤1+O_{a,b}(X g gcd(e,y) log log(3X)/(h e²)),

using φ(he)≫he/log log(3X) for he≤2X. For each e, the sum of gcd(U,φ(he)) over U≤2B is ≤2B τ(φ(he)) by grouping divisors. Also
    
    ∑_{e≥Z} gcd(e,y)/e² ≪ τ(|y|)/Z.

Indeed bound gcd(e,y) by the sum of all divisors of |y| which divide e, and sum reciprocal squares of multiples, distinguishing divisors above and below Z. Summing e and U gives O_ε(X^ε B(Z²+X/(hZ))).

If no middle divisor exists, n/h has a prime p>2Z². Otherwise either such a divisor is already a prime, or multiplying primes below Z until first passing Z gives one below Z². Write n=hup with u≤2W/(2Z²). For every prime p|n, p−1 divides φ(n), including repeated p. It follows that
    
    p−1 | U(Ahu+y),

because An+y=Ahu(p−1)+(Ahu+y). The right side is nonzero on the nonresonant labels. For each u,U it has O_ε(X^ε) positive divisors, uniformly since all parameters have polynomial size in X in the stated range. This contributes O_ε(X^ε B W/Z²). We have established

    #{X≤n≤2X : h|n, nonresonant, G(n)≥X/B} ≪_ε X^ε B (X/h)^(2/3).

Summing G on dyadic size bins with B from a fixed constant up to a multiple of X, absorbing the logarithm in ε, gives O_ε(X^(5/3+ε) h^(−2/3)). This argument needs neither a prime distribution theorem nor any condition that p exceeds hu.

## Window summation

Use gcd(n,y)² ≤ ∑_{h|gcd(n,y)} h². After summing h the weighted gcd bound is O_ε(X^(5/3+ε)|y|^(4/3) τ(|y|)). Since |y|≪t, a dyad of labels for fixed t,k costs O_ε(H t^(4/3+ε) X^(−4/3+ε)/log H). Each ratio determines at most one squarefree label by the previously proved Euler-ratio injectivity. The dyads start at X≫H|k|/t. Their sum is geometric, the nonzero k sum converges with exponent −4/3+ε for sufficiently small ε, and ∑_{t≤T} t^(8/3+ε)≪T^(11/3+ε). Absorbing perturbations in the arbitrary H^ε gives the claimed estimate.

A separate review independently recovered the count and corrected an unnecessary primality-size condition in the large-prime branch. The companion integer program tests the congruence and divisibility identities, independently of the asymptotic reasoning.
