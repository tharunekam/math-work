# Lower tail of survivor counts

Let P be the product of the primes at most x. Every choice of one residue per prime is a translate of the zero-residue sieve, by the Chinese remainder theorem. For b modulo P, write X_L(b) for the number of n in [1,L] such that gcd(b+n,P)=1.

If some interval of length H is covered, it contains H−L+1 covered intervals of length L, with distinct initial residues as long as H < P. Thus a sufficient condition excluding coverage is

    ∑_{b mod P} exp(−t X_L(b)) < H−L+1

for some t>0. This bound needs a one-sided estimate. The exact normalized sum is

    ∑_{T ⊆ {1,…,L}} (exp(−t)−1)^|T| ∏_{p≤x} (1−ν_p(T)/p),

where ν_p(T) is the number of distinct residues represented by T. Expand the product of 1+(exp(−t)−1) times each site indicator, then use independence of b mod p as b ranges over a full period.

**A partial bound for the actual residue model.** Fix any profile of residues through z<x, with S the remaining sites in [1,L]. Choose the remaining residues independently and uniformly. The expected final survivor count is μ = |S|∏_{z<p≤x}(1−1/p). Changing the choice at p changes the count by at most ⌈L/p⌉. Indeed, the old and new p-rows among sites surviving all other rows both have cardinality at most ⌈L/p⌉, and the change is their difference. The bounded differences inequality gives

    Pr(final count = 0) ≤ exp(−2 μ² / ∑_{z<p≤x} ⌈L/p⌉²)

whenever μ>0 and the sum in the denominator is nonzero.

For fixed ε>0 and fixed 0<α<min(1,(1+ε)/2), take L proportional to x^(1+ε) and z=x^α. The ordinary lower-bound linear sieve yields |S| ≫ L/log x uniformly in the initial choices. Mertens' theorem makes the remaining product bounded away from zero. Partial summation of the prime number theorem gives ∑_{p>z}1/p² ≪ 1/(z log z), so the conditional probability is at most exp(−c x^α/log x) for large x. Constants may depend on ε, α, and the interval-length factor.

This estimate allows exceptional assignments. With the initial profile fixed, any one completion has probability ∏_{z<p≤x}1/p = exp(−(1+o(1))x). The exponents do not suffice to exclude such a completion. Obtaining the required lower-tail bound at every dyadic cutoff remains open in this work. No Lean proof of this probabilistic argument is claimed.

[Linear sieve](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)

## Where Fourier cancellation would have to enter

Let V=φ(P)/P. For d|P let c_d(n) be the Ramanujan sum. The Chinese remainder theorem and the prime-modulus formula give the exact expansion

    X_L(b)/V = L + ∑_{1<d|P} μ(d)/φ(d) ∑_{h=1}^L c_d(b+h).

For each d>1, expanding c_d(n)=∑_{r|gcd(d,n)} r μ(d/r) bounds the absolute value of the inner sum by σ(d). The expected term cancels because ∑_{r|d} μ(d/r)=0; the count of multiples of r differs from L/r by less than one. For squarefree d, σ(d)/φ(d)=∏_{p|d}(1+2/(p−1)). Expanding this product and counting multiples gives

    ∑_{d|P, d≤D} σ(d)/φ(d) ≤ D ∏_p (1+2/(p(p−1))) ≤ e² D.

The last inequality uses ∑_{n≥2}1/(n(n−1))=1. This provides a uniform error bound for all frequencies with d≤D. For example, if D≤κL/(2e²), a uniform lower bound of −(1−κ)L on the remaining signed sum would imply X_L(b) ≥ κLV/2 for every b. Here 0<κ<1 may depend on ε. The remaining sum contains squarefree products of small primes whose product exceeds D. Separate absolute bounds on their contributions do not give this one-sided estimate.

For comparison, Parseval gives a full-period variance bound. For each d, summing the squared exponential sum of [1,L] over *all nonzero* frequencies mod d gives r(d−r), where r=L mod d. This is at most Ld and bounds the sum over primitive frequencies. Hence Var(X_L) ≤ L V² ∏_{p≤x}(1+p/(p−1)²) ≤ eLV. Chebyshev's inequality then bounds the proportion of empty intervals by e/(LV). This controls typical translations while permitting the exceptional translations in the problem.

## Exact variance over all translates

There is also an elementary bound with constant 1. With P squarefree, put

    t_d = ∏_{p|d} (1/p) ∏_{p|P/d} (1−2/p)       (d divides P).

For b uniform modulo P, the probability that b and b+h are both units is ∑_{d|P, d|h} t_d. At a prime p the local probability is 1−2/p plus (1/p) times the indicator of p|h, which proves the formula by multiplication. For d|P write r_d = L mod d. Counting ordered pairs in [1,L] that agree modulo d gives L²/d + r_d(1−r_d/d), by squaring the occupancies of the d residue classes. The product identities ∑ t_d/d = V² and ∑ t_d = V then yield

    Var(X_L) = ∑_{d|P} t_d r_d (1−r_d/d) ≤ LV.

For L>0 this gives Pr(X_L=0) ≤ 1/(1+LV) by the one-sided variance inequality. The exact formula treats all choices of residues. Its probability bound still permits individual covered intervals at the lengths in the conjecture.
