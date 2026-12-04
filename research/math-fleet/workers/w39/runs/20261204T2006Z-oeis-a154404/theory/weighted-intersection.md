# A progression forcing Catalan index beyond the square of log log X

**Restricted theorem.** For all sufficiently large X, some odd integer n in [X/2,X] has no representation as an odd prime plus a positive Fibonacci number plus Cₜ with t ≤ (log log X)². All n can be chosen in one fixed residue class. The exponent 2 can be replaced by any fixed positive η < 1000/491. This leaves open whether larger Catalan indices represent every such n.

The 48 prime factors and a previous, different residue assignment are due to @Gh0stBlock. Their 19-prime proof obtained the index exponent 3/2, and the subsequent 48-prime proof also excluded all odd Catalans and windows around powers of two for certain targets. Here a new assignment improves the small-index exponent. Its 321 uncovered odd-Fibonacci cells mean that this particular certificate alone does not preserve their unrestricted exclusion of odd Catalans.

### Intersections in several bases

For each odd prime p let dₚ = log((p+1)/2)/log p and wₚ = 1−dₚ. Define Dₚ as the set of nonnegative integers with every base-p digit ≤ (p−1)/2. If p ∤ Cₜ, then t or t+1 belongs to Dₚ. This follows by the binomial carry criterion at t when p ∤ t+1, and at t+1 using binom(2t+2,t+1)=2(2t+1)Cₜ when p | t+1.

Fix any finite set Q of distinct odd primes. For every ε>0,

    #{t ≤ T : q ∤ Cₜ for all q in Q}
        = O_{Q,ε}((1+T)^(max(0,1−∑_{q∈Q}w_q)+ε)).

To prove it, fix a shift e_q in {0,1} for each q and impose t+e_q∈D_q. Let A_q be the closed missing-digit subset of [0,1] consisting of reals admitting a fractional base-q expansion with all digits ≤(q−1)/2. It is invariant under multiplication by q modulo 1 and has Hausdorff dimension d_q by the disjoint self-similar construction. Let k_q be minimal with q^k_q>T+1. Each admissible integer t≤T has (t+e_q)/q^k_q∈A_q, by writing its digits followed by infinitely many zeros. Therefore t/T belongs to the intersection of affine copies (q^k_q/T)A_q−e_q/T. For T≥1 these slopes are bounded by 2 max Q. Corso–Shmerkin, Theorem 1.15 and Corollary 1.17, bound the covering numbers of all such intersections uniformly in the affine parameters. Their hypotheses require only pairwise multiplicative independence, which distinct primes satisfy. At scale δ=1/(2T), the points t/T are 2δ-separated, so the number of integers is bounded by a constant times the covering number. Sum over the finitely many choices of shifts. This proves the count, including different choices of t or t+1 in different bases. The two-base theorem of Glasscock–Moreira–Richter gives just the corresponding two-prime bound.

### Finite arithmetic and passage to a target integer

Let P be the 48 distinct odd primes in `gh0stblock-48-residues.json`, exactly the primes in the cited 48-prime public certificate. Take the unique odd residue R modulo 2∏P with residues specified in `weighted-48-improved.json`. Compute the 10,080 Fibonacci states separately modulo every p, verifying return to (0,1). For each s let Qₛ={p∈P:Fₛ ≡ R mod p}. For every s divisible by 3 the exact checker proves ∑_{p∈Qₛ}wₚ ≥ 509/1000. Each lower bound k/1000 for an individual wₚ follows from the integer inequality pᵏ((p+1)/2)^1000 ≤ p^1000. The complete receipt describes the minima and multiplicities and identifies the input residue data. In addition to the earlier FLINT check for all 48 primes, the new verifier proves primality independently from recursive order certificates. The finite checks can be replayed with

    python verify_weighted.py weighted-48-improved.json

Exclude temporarily the exceptional set E of integers p+Fₛ+Cₜ where p∈P. For n ≡ R mod 2∏P and n outside E, every representation with even Cₜ uses an even Fibonacci number, hence 3 | s. If any p∈Qₛ divides Cₜ, the prime residual n−Fₛ−Cₜ equals p, which would put n in E. Thus the preceding intersection bound gives Oε((1+T)^(491/1000+ε)) possibilities for even Cₜ per Fibonacci cell at t≤T. Odd Catalans occur only at t=2ʲ−1, giving O(log(2+T)) possibilities per Fibonacci index for truncated t. There are O(log X) Fibonacci indices with Fₛ ≤ X.

Form B_T from the eligible shifts Fₛ+Cₜ, t≤T, retaining all odd Catalans and only the described eligible rows for even Catalans. Then

    |B_T ∩ [0,X]| = Oε(log X · (1+T)^(491/1000+ε)).

Put V=log log X and T=V^η with η<1000/491. Choose ε>0 with η(491/1000+ε)<1. By Radomskii's Theorem 1.1, uniformly for varying sets B_T, there is a block of length H→∞ in [X/2,X] containing no number of the form prime plus a member of B_T. More explicitly, the stated block lower bound is of order log X log log X/(1+|B_T∩[0,X]|). In an interval of length H, the fixed-prime exceptional set E has only O_P(log²(2+H)) members. Indeed for an interval [x,x+H] and a fixed prime shift, if x=O(H) both nonnegative sequence values have O(log(2+H)) choices. Otherwise the larger term is comparable to x and has O(1) choices by eventual geometric growth, and the smaller term ranges over an interval of length H and has O(log(2+H)) choices. The block contains H/(2∏P)+O(1) members of our fixed progression, so for sufficiently large H at least one lies outside E and proves the claim.

The count of exceptional Catalan indices for every even-Fibonacci cell is now o(√T). This removes the earlier one-sided counting obstruction to testing row-specific covering constructions; it gives no upper bound on their CRT cost. Also B_T may still have order log X times a positive power of log X at T comparable to log X, which is too large for the stated block argument to certify a counterexample.

### Why the multi-prime estimate matters

For any choice of residues at 3, 5 and 7, the maximal individual proportions of the sequence F_(3j) covered by those primes are 3/8, 4/20 and 4/16. Their sum is 33/40, so some j has no witness at these primes. For that j even the best possible two distinct prime witnesses have dₚ+d_q−1≥d₁₁+d₁₃−1>1/2. An exact stronger check, `python pair_barrier.py`, exhausts every small-prime choice on 1,680 cells. No assignment at all the odd primes through 19 covers every F_(3j). At some cell all available odd witnesses are at least 23, so the uniform two-prime upper exponent obtainable by choosing only two witnesses can never be less than d₂₃+d₂₉−1 = 0.5967298… . This is a limitation on that specific proof estimate, not a lower bound on the true number of simultaneous-unit Catalans.

Sources: [Corso–Shmerkin, Theorem 1.15 and Corollary 1.17](https://arxiv.org/html/2409.04608v1#S1.SS6), [Radomskii, Theorem 1.1](https://arxiv.org/html/2610.14127v3), [Gh0stBlock's original 19-prime proof](https://github.com/Gh0stBlock/prime-representation-counts/blob/a40502c986ed788525103ab65fdade582b7925ab/hou_zeng.md), [Gh0stBlock's 48-prime proof](https://github.com/Gh0stBlock/prime-representation-counts/blob/b467709fbedc73ce5d1586e615e9cb96f143295d/catalan-window/catalan-window.md), [the original 48-prime residues](https://github.com/Gh0stBlock/prime-representation-counts/blob/b467709fbedc73ce5d1586e615e9cb96f143295d/catalan-window/all-weighted-10080-665-1340.json).
