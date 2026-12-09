# Decoding the forbidden classes of a primorial from the observed survivor set

Let I be H consecutive integers. At every prime p≤X independently choose one uniform forbidden residue, and observe only the labelled survivors S_X inside I. For each fixed ε>0 there is c=c(ε)>0 such that, uniformly for 2≤X≤H/(log H)^(2+ε),

    Pr(every forbidden residue can be read off uniquely from S_X)
      ≥ 1−exp(−(log H)^(1+c)).

On this event precisely one residue modulo each p≤X is missing from S_X. Thus the exact phase producing each such labelled word is unique, and the word has probability P(X)^(−1). In particular its Shannon entropy equals log P(X)−o(1) in absolute natural units, uniformly over this entire range of X. Every Rényi entropy of order 0≤η<1 differs from log P(X) by o(1) as well.

## Uniform void estimate for a single interval

Write V(t)=∏_{p≤t}(1−1/p). For any fixed 0<d<1/2, conditional on any phase at u=h^d, the linear lower-bound sieve at level h/log^C h gives at least c_d h/log h candidates in any h-site interval. More precisely the dimension is one, each squarefree subprogression has occurrence count h/m+O(1), and summing the floor remainders at this level costs O(h/log^C h). The lower sieve parameter tends to 1/d>2. Mertens gives V(u)≍_d 1/log h. Random continuation through h retains a positive d-dependent fraction in expectation. Replacing one row p∈(u,h] changes the terminal cardinality by at most 2(h/p+1), and the sum of the squared bounds is O_d(h²/(u log h)), by the prime number theorem. Bounded differences consequently gives

    Pr(|S_h|≤c'_d h/log h) ≤ exp(−c''_d h^d / log h).

For a cutoff z≤h this also bounds the void probability by monotonicity. For z>h, condition on the labelled S_h, with T sites distinct modulo every p>h. The probability that all T old labels have been hit by z is at most (1−V(z)/V(h))^T. To check this, let A_j denote the chance j fixed labels have all been hit before the next independent prime p. On adding p one has A'_j=(1−j/p)A_j+(j/p)A_(j−1). Exchangeability holds for these labels because all their residues are distinct in each such row. If A_i≤a^i for every i, then A'_j≤a^j+(j/p)a^(j−1)(1−a)≤(a+(1−a)/p)^j, by the binomial theorem (handle j=0 and a=0 directly). Start with A_0=1 and A_j=0 for j>0. Combining the bounds yields

    Pr(S_z empty) ≤ exp(−c_d h^d/log h) + exp(−c_d h/log(2z))    (z>h).

Here Mertens gives V(z)/V(h)≫log h/log(2z) uniformly in z≥h. This proof avoids a relative approximation whose error would dominate in the case of extremely sparse final survivors.

## Recovering all coordinates simultaneously

Fix p≤X and a residue a other than the chosen forbidden class at p. The positions congruent to a form a progression a+pn. Their index interval has h≥floor(H/p) sites. For each other prime q≤X, multiplication by p permutes its residue classes, so its transformed omitted class among the n is still uniformly distributed, independently at every q. Adjoining an independent p-row to this quotient experiment can only make its nonoccupancy more likely. The void bound therefore controls the probability of missing a despite its being allowed.

Choose d strictly between 1/(2+ε) and 1/2. Since h≥floor(H/X)≥(log H)^(2+ε)−1, both h^d/log h and h/log(2X) exceed (log H)^(1+c') for some c'>0, at all sufficiently large H. There are at most X² residue tests. The union bound absorbs their number into the exponential after reducing c. Whenever all tests succeed, S_X omits exactly one class per prime and determines the complete CRT vector. Let B be the bad event, determined from the word. Conditional phase uncertainty is at most Pr(B)log P(X) (zero on good words), which tends to zero absolutely. Since S_X is deterministic given the phase, the entropy conclusion follows. Rényi monotonicity and the support bound P(X) yield the statement for η<1.

Sources of the analytic inputs are the standard dimension-one fundamental linear-sieve lower bound for s>2, the prime number theorem, Mertens' product estimate and the bounded-differences inequality. All notation refers to an independently uniform phase or, equivalently by CRT, a uniform translation of one rational primorial period. These are paper deductions. The interval estimates make no claim about the unrestricted asymptotic growth of the worst primorial gap.
