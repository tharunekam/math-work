# Upper bounds for the distribution of matching lengths over one period

Let P=lcm(1,…,n), let X be uniform on the residues modulo P, and let f(n,m) be the least **open** interval length for a full matching. The following average estimate has an elementary proof:

    E f(n,X) ≤ n exp((log 2+o(1)) log n / log log n).

All logarithms are natural. Below we also give a finite bound valid for every n and every integer moment order k≥3. The comparison point is Erdős and Pomerance, *Matching the natural numbers up to n with distinct multiples in another interval*, Theorem 6, which has coefficient 1.6825… with the right endpoint included. That endpoint convention changes the minimum by one. The argument concerns the distribution over shifts. The catalog conjecture asks for the maximum over all shifts.

## Moment estimate without constants depending on k

Write H_n=1+1/2+…+1/n and t_n(x)=#{d≤n: d divides x}. For every positive integer k,

    E[t_n(X)^k] ≤ H_n^(2^k−1).

To prove this, expand the kth power into a sum over ordered k-tuples (d₁,…,dₖ). A tuple contributes the reciprocal of its least common multiple, since this least common multiple divides P. For each nonempty subset S of the k indices, form an integer c_S as follows. For each prime p and every level j≥1 up to the largest p-adic valuation in the tuple, give one factor p to the component indexed by S={i: p^j divides dᵢ}. Then dᵢ is the product of the c_S with i in S; the least common multiple is the product of all the c_S. Each c_S divides at least one dᵢ, hence is at most n. The tuple is recovered by the indicated products. Summing 1/product(c_S) over the whole box [1,n]^(2^k−1) gives the stated upper bound. No independence or distinctness of the dᵢ is required.

## Tail bound and integration

For an integer b≥1, each divisor d≤n has at least b hits in nb consecutive integer slots. If each of those slots has t_n≤b, any s rows send at least bs incidences to their neighborhood and every occupied slot receives at most b incidences. Hall's theorem gives a matching. Uniform translation in the cyclic period, the union bound over nb slots, and the moment estimate imply

    Pr{ f(n,X)>nb+1 } ≤ min(1, n H_n^(2^k−1) b^(1−k)).

Define T as the least positive integer b for which the nb slots suffice. Put M=n H_n^(2^k−1) and b₀=ceil(M^(1/(k−1))). Summing Pr{T>b} over b≥0 gives

    E T ≤ b₀ + 1 + b₀/(k−2),       E f(n,X) ≤ n E T+1.

Indeed the first b₀ terms contribute at most b₀ and the remaining sum is bounded using its first term and the integral of (b₀/x)^(k−1) from b₀ to infinity. No separate worst-case estimate is used.

Take k=floor((log log n−2 log log log n)/log 2) for sufficiently large n. Then 2^k≤log n/(log log n)^2 and (2^k−1)log H_n=o(log n). It follows that log b₀ ≤ (log 2+o(1))log n/log log n, proving the display. The same tail estimate proves that for fixed A>0 and any C>(A+1)log 2, a window of n ceil(exp(C log n/log log n)) slots fails on at most an n^(−A) fraction of shifts, for all sufficiently large n.

## A restriction on the period of any exceptional divisor family

If a set of divisors D witnesses failure at a particular offset for width nb, then that same family witnesses failure at every offset in the same class modulo lcm(D). Its density among all offsets is at least 1/lcm(D). Consequently

    lcm(D) ≥ b^(k−1) / (n H_n^(2^k−1)).

In particular, for b≥n^ε with fixed ε>0, any such witness has log lcm(D) ≥ (ε/log 2−o(1)) log n log log n, using the same k. This conclusion constrains an exceptional family without requiring that its moduli be prime.

The accompanying Python script independently evaluates exact truncated moments by grouping tuples by their least common multiple and by counting divisor incidences in a full period. The asymptotic inequalities above have a written proof. No Lean kernel or official upstream checker receipt is claimed for them.

Source: https://math.dartmouth.edu/~carlp/PDF/matching.pdf (Theorem 6 and its use of the degree criterion).
