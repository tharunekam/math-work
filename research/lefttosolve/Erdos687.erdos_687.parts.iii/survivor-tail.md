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
