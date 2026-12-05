# A free prime-power part contains at least log₂(X) distinct ordinary primes

Let n be an even unitary perfect integer. Write a=v₂(n)=2^t m with m odd, let q^j divide m with q an odd prime and j≥1, and put L=2^t q^(j−1) and X=2^L. Suppose the cyclotomic component C=(X^q+1)/(X+1) is free in the sense of [the component partition](GENERAL-DIVISOR-BUDGET.md). Let S be its ordinary prime divisors and all their ordinary descendants. Then, for each k=1,…,L, **at least L−k+1 distinct primes v in S satisfy**

    v ≥ 2^k(X−1)+1.

In particular |S|≥L and its largest root prime is at least X²−X+1. Equality in these two bounds occurs for X=4, q=3 in the unitary perfect integer 87360, where the full part is {7,13}. If L≥2, the size of the ambient integer also satisfies

    n > 2^[a+L²+L(L+1)/2−1] ≥ 2^[a+3L²/2].

These bounds apply separately to each free prime-power component, including components of an integer with arbitrarily many repeated odd primes.

## Weights of the whole part and its subtrees

The [root-tree cancellation](PRIME-POWER-ROOTS.md) gives W=∏_(v∈S)(v+1)/v=(1+1/X)/(1+X^(−q)). Every v>X. For its full descendant tree T_v, set K_v=∑_(w∈T_v) v₂(w+1). The same cancellation gives v W(T_v)=2^K_v. Hence h_v=K_v−L is a positive integer, and

    v = 2^(L+h_v)/W(T_v) > 2^(L+h_v)/(1+1/X) > 2^h_v(X−1).

Put U=∑_(v∈S) 2^(−h_v). Expansion of the whole product gives W≥1+∑1/v. Also 1/v>2^(−K_v) because W(T_v)>1. Since W<1+1/X, these inequalities give U<1.

For the lower bound, the elementary product inequality 1−∏(1−x_i)≤∑x_i for x_i∈[0,1] gives 1−1/W≤∑1/(v+1). For each of these summands,

    1/(v+1) = 2^(−K_v) W(T_v without its root v) ≤ 2^(−K_v)W.

Thus U≥X(W−1)/W². With u=1/X, its right side is

    (1−u^(q−1))(1+u^q)/(1+u)² ≥ (1−u)/(1+u) > 1−2u.

Here q≥3 gives 1−u^(q−1)≥1−u². In particular

    1−2^(1−L) < U < 1.

## Counting the binary places

In the finite sum for U, replace two copies of 2^(−h) by one copy of 2^(1−h) whenever an exponent repeats. The value stays fixed, the number of terms falls, and no term of exponent zero can appear since U<1. After finitely many carries all exponents are distinct. Every binary place 1,…,L−1 must occur: if a place i in this range were missing, including all the other positive places would give value at most 1−2^(−i)≤1−2^(1−L). There must also be a term of exponent at least L, since the first L−1 places alone sum to the excluded lower endpoint.

For any k, carrying never increases the number of terms with exponent at least k. The original list of h_v therefore had at least L−k+1 such terms for every 1≤k≤L. The displayed bound on v gives the prime-count assertion. An ancestor of a vertex is larger, so a root attains the claimed largest-prime threshold.

In particular the number N of terms is at least L, and summing the rank-count inequalities gives ∑h_v≥L(L+1)/2. Therefore

    ∏_(v∈S) v > [2^L/(1+2^(−L))]^L · 2^[L(L+1)/2].

For L≥2, (1+2^(−L))^L≤exp(L/2^L)≤exp(1/2)<2. The product comprises distinct odd divisors of n and is coprime to 2^a. This proves the stated lower bound on n.

## Consequence for the multiplicity exception

If a=2m with m odd and Ω(m)>R+1, where R is the sum of the exponents of all repeated odd primes of n, the [100-billion cutoff](HUNDRED-BILLION-CUTOFF.md) gives a free part with L=2s≥2·10^11 and a≥2·10^22. As a result:

* n has at least **200,000,000,000 distinct ordinary odd prime factors**.
* At least 100,000,000,001 of them are ≥2^100000000000(2^200000000000−1)+1.
* **n>2^(8·10^22)**. Separately, [counting the distinct terminal prime exponents](TERMINAL-EXPONENT-COUNT.md) gives a largest odd prime greater than 2^500000000000.

The count and size argument uses exact subtree identities and a binary expansion. The numerical threshold in the last paragraph additionally uses the earlier finite congruence and proper-factor proof. These are independently reviewed mathematical results. The full prime-count conclusion currently has no Lean kernel receipt.

## Reproducing the finite checks

Run `python3 verify_dyadic_subtrees.py` from this directory. The exact-integer replay enumerates 114,905 binary multisets with weight below one, tests 222,946 multiset-and-length pairs satisfying the strict lower bound, and checks every eligible prime-power component of the five known even unitary perfect integers. It finds the two predicted free components, both with q=3 and X=4. The general bound above follows from the argument for arbitrary finite trees.
