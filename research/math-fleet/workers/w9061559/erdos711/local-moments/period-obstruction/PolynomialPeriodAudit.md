# Polynomial tests on a deficient interval

Let D be a nonempty set of distinct positive integers at most n, s=|D|, P=lcm(D), H=nb and b a positive integer. Suppose an H-slot interval has fewer than s neighbors for D. Use an integer center c so all slots have the form c+y with |y|≤ceil(H/2), and write U for the relative neighbor slots. Every row has at least b hits because it has one hit every d≤n slots. Necessarily b<s≤n and |U|≤s−1.

## A polynomial test, including partial coincidences

For any nonzero F∈Z[Y] of degree r<b put E={d∈D : d divides F(−c)}. At every hit y of a row d∈E, the congruence y≡−c modulo d implies d divides F(y). A nonzero polynomial loses at most r integer slots to its zeros. Consequently

    (b−r)|E| ≤ ∑_{y∈U, F(y)≠0} #{d∈E : d divides F(y)}
             ≤ (s−1) max_{y∈U, F(y)≠0} τ_n(|F(y)|),

where τ_n(x) counts the positive divisors of x not exceeding n. If E is empty the inequality holds with zero terms. If E=D, the rightmost maximum is at least b−r+1. Absolute values and removal of zero values are essential.

For every prime power p^e exactly dividing P, fix d∈D attaining this exponent. If P divides F(−c), at least b−r distinct slots of that row have nonzero F(y) divisible by p^e. Multiplying over the slots first, then over the distinct primes, gives

    P^(b−r) divides ∏_{y∈U, F(y)≠0} |F(y)|.

Thus the maximum nonzero absolute value is also at least P^((b−r)/(s−1)). This bound becomes stronger as the period increases.

Let T_n(t)=min{x≥1:τ_n(x)≥t}. For every nonconstant F of degree 1≤r<b, take R to be a least absolute residue of F(−c) modulo P and apply both conclusions to F−R. With ||x||_P denoting the distance from x to a multiple of P, this gives

    ||F(−c)||_P + max_{window y}|F(y)| ≥ max{T_n(b−r+1), P^((b−r)/(s−1))}.

In particular ||kc||_P+|k|ceil(H/2) is at least max{T_n(b),P^((b−1)/(s−1))} for every nonzero integer k when b≥2. These are restrictions on the center in its own residue class modulo P.

## The coefficient box

Write T=T_n(b−r+1) and B=max(1,ceil(H/2)). Consider integer coefficient vectors with

    0≤a_i≤floor((T−1)/((r+1)B^i)),    0≤i≤r.

If two such vectors have the same value of ∑a_i(−c)^i modulo P, their difference defines a nonzero polynomial G of degree at most r. Its value at each relative slot has absolute value ≤T−1. Its congruence makes E=D, contradicting the divisor count. A nonzero constant difference also gives the contradiction. Hence

    P ≥ ∏_{i=0}^r (1+floor((T−1)/((r+1)B^i))).

For fixed 0<ε<1 and b=ceil(n^ε), Wigert’s upper bound gives log T≥(ε/log 2−o(1))(log n)(loglog n) uniformly for r=O(loglog n), even if the ordinary divisor count replaces τ_n. Taking r≈ε loglog n/((1+ε)log 2) therefore gives

    log P ≥ (ε²/(2(1+ε)(log 2)²)−o(1)) (log n)(loglog n)².

Indeed log(1+floor x)≥log x, so summing yields at least (r+1)(log(T−1)−log(r+1))−r(r+1)log B/2. The factor 1/2 is the triangular sum of the monomial exponents.

The sharper truncated threshold in TruncatedDivisorThreshold.md has log T≥(c_ε−o(1))(log n)^{1/(1−ε)} at every polylogarithmic degree r=o(b). Taking r≈[c_ε/(1+ε)](log n)^{ε/(1−ε)} yields

    log P ≥ (c_ε²/(2(1+ε))−o(1)) (log n)^{(1+ε)/(1−ε)},
    c_ε=((1−ε)/e)^{1/(1−ε)}.

## Comparison with the stronger period-only bound

In each row choose an even length L₀=2 floor(b/2) progression of consecutive hits. For large n, Chen–Korsky Lemma 2.1 gives s≫L₀³/κ² since the union of the chosen progressions has at most s−1 elements. Here κ≤max_{t≤H}τ(t). Writing L=log n, Wigert’s theorem implies

    log s ≥3εL−[2(1+ε)log 2+o(1)]L/log L.

Now s≤τ_n(P) because every member of D divides P. When 0<ε<1/3, the inverse estimate in TruncatedDivisorThreshold.md gives

    log P ≥ (c_(3ε) exp(−2(1+ε)log 2/(1−3ε)²)−o(1)) L^{1/(1−3ε)}.

This exponent is strictly greater than (1+ε)/(1−ε). At ε=1/3, log P eventually exceeds every fixed power of log n, by applying the same divisor-count implication with any fixed θ<1. At ε>1/3 the incidence lower bound contradicts s≤n for all sufficiently large n. The separate content of the polynomial argument concerns each deficient center and its polynomial values, including partial row coverage and the multiplicative bound at large P.

The previously stated n^{1+o(1)} question for arbitrary offsets remains open. The bounds here are necessary conditions on any hypothetical deficient family.

Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Section 2, Lemma 2.1. https://arxiv.org/html/2607.26450v2. Wigert’s maximal divisor-order statement is summarized in the abstract of *The maximal size of the k-fold divisor function for very large k*, https://www.mathjournals.org/jrms/2020-035-004/2020-035-004-005.html.
