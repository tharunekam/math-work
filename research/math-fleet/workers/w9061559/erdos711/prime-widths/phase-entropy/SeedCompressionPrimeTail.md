# Seed compression and an exponential upper tail for prime-phase matching

Status: written elementary proof; finite checks are not Lean or stock acceptance. No claim about worst-case matching.

## 1. A deterministic certificate

Let m distinct labelled rows each have k distinct sites and let their union A have s<m sites. For an integer q>=2 put
    delta = 1/q + 2(q-1)/k.
There is a set E of seed rows, and a set F of nonseed exceptional rows, with
    |E|+|F| <= floor(delta m),
such that every other row has at least ceil(k/2) sites in U, the union of the seed rows. In particular |U|<=m-1.

Proof: sample each row independently with probability 1/q. If a site has degree h, its probability of being uncovered is a^h, a=1-1/q. Let Z count uncovered incidences over all rows (not just uncovered sites). Then
    E[Z]=sum_{x in A} h(x) a^h(x) <= s(q-1),
because h a^h <= sum_{i=1}^h a^i <= q-1. Declare a nonseed row exceptional if it has fewer than ceil(k/2) covered sites. Each such row contributes more than k/2 uncovered incidences (also for odd k). Thus |F|<=2Z/k. The expectation of |E|+|F| is <=m/q+2s(q-1)/k <=delta m. Some outcome meets the stated bound by integrality. This proof does not assume bounded starts, arithmetic structure, or independence of the site degrees. Sampling can also be derandomized by conditional expectations of k|E|+2Z.

## 2. Exact probability bound

Consider N distinct labelled moduli p in [P,X], P>=1. Each row has an independent uniform residue a_p modulo p. For every p and residue fix beforehand any deterministic k-site row of integers, all congruent to a_p modulo p. Its position may depend arbitrarily on that residue, but not on other random residues. Let H_m be the event that some m rows have union size <m. Set
    b_m = min(1, floor((m-1)/ceil(k/2))/P),
    e_m = min(m,floor(delta m)).
Then
    Pr(H_m) <= min(1, binom(N,m) sum_{j=0}^{e_m} binom(m,j) 2^j b_m^(m-j)).
The convention 0^0=1 applies.

Fix D of size m, and a partition into E (seed), F (exceptional) and G (good) satisfying the preceding size bound. Expose the seed residues only. If |U|>m-1, this partition cannot certify deficiency. Otherwise for each good row, at least ceil(k/2) distinct sites of U must occupy its residue class. The number of residue classes with this capacity is at most floor((m-1)/ceil(k/2)), since classes partition U. Thus the conditional probability of the required event at each good row is <=b_m. The independent residue variables of good rows remain independent after exposing the seeds. Ignore all constraints on F. Multiplying and summing over partitions gives the formula. In particular, if delta<1 and 2m/(Pk)<=1,
    Pr(H_m) <= binom(N,m) 3^m (2m/(Pk))^((1-delta)m).
No independence between candidate sites is required.

## 3. Prime rows and the dyadic tail

For primes in (X/2,X], N<=X, P=X/2. Choose k>=4, q=ceil(sqrt(k)), so delta<=3/sqrt(k). The probability bound is at most
    [(12e/k)(Xk/(4m))^delta]^m
using binom(N,m)<=(eX/m)^m. For sufficiently large X, uniformly for
    32^2 (log X/log log X)^2 <= k <= X,
this is <=k^(-m/2). Indeed delta log(Xk/(4m))<=6 log X/sqrt(k)<= (6/32) log log X; log k >= (2-o(1)) log log X, and log(12e) is eventually negligible. If k>N matching is automatic. The same bound is valid when k is chosen as a function of a larger scale: for X below the absolute threshold, k>=N eventually suffices.

Assume the row for each prime is a k-term integer AP of that prime's step and k-1<P. Two different rows share at most one site: otherwise their common-site distance is at least the product of their coprime steps, exceeding both spans since the other prime exceeds k-1. In a deficient m-row family, sum h^2 >= (mk)^2/s > m k^2, whereas sum h^2 = mk + 2 sum_{p<r}|S_p intersect S_r| <= mk+m(m-1). Hence m>=k^2-k+2. Union bounding over m yields failure probability <=2 k^(-(k^2-k+2)/2) for k>=4. If k-1>=P for a dyadic band, then N<=ceil(X/2)<=k (integer rounding), and matching is automatic. For small X one may simply use k>=N.

For all primes <=n, split into disjoint dyadic bands (X/2,X] with X a power of two, X<=2n, and disjoint consecutive blocks of kX slots. Each prime row consists of its first k multiples in its band's block. Relative residues are independent uniform under uniform global offset modulo the primorial, by CRT, and the row is a deterministic function of its own residue. The total allocated width is <=4nk. Take k=ceil(2048 (log(2n)/log log(2n))^2) for sufficiently large n (the function is eventually increasing, so the band thresholds hold). The total failure probability is at most
    2(1+ceil(log_2 n)) k^(-(k^2-k+2)/2)
    = exp(-Omega((log n)^4/(log log n)^3)).
This is an unconditional elementary large-deviation bound for prime matching, not a statement about all offsets.

## 4. Conditional stronger polynomial-length tail

The existing written sparse-period bound, SparsePeriodSets.md equation (2), gives for any deficient m-row family of steps <=X
    k <= C m^(1/3) exp(C Phi(X/m)),
where Phi is the inverse-density subpower function defined there. This follows from its SDR corollary (adjust C harmlessly). For k=ceil(X^eta), fixed 0<eta<1/3, uniformly exp(C Phi(X/m))=X^o(1)=k^o(1); hence m>=k^(3-o(1)). Combining with the seed certificate gives failure probability <= exp(-k^(3-o(1))) in the prime band, conditional on that written analytic estimate. No new worst-case bound follows; the number of possible CRT offsets is exponential in X, and the failure estimate need not be smaller than its reciprocal. In particular this does not solve the modular child or the cash root.

## Scope

The finite seed lemma and probability bound are independent of previous analytic manuscripts. The polynomial-length strengthening uses the earlier written sparse bound, not an independently kernel-verified theorem. This note intentionally separates the deterministic certificate, the independent-phase probabilistic argument, and the still-open worst-case question. No historical priority claimed.
