# Large atoms of the random primorial sieve and the growth of Erdős 687

Let S(H,X) be the labelled survivor word in an interval of H integer sites for independent uniform forbidden residues through X. Let P=∏_{p≤X}p, N=π(X), and

    m(H,X) = −log max_D Pr(S(H,X)=D).

This is the min-entropy of the full binary word. A fixed beginning of the interval suffices since translating it permutes the CRT phases. The quantity m is nondecreasing in H. Take C(X) to be the largest H with m(H,X)≤N, for all sufficiently large X. Below the two smallest cutoffs this threshold can be infinite. The following sandwich relates a probabilistic observation to the worst-case interval covering problem.

**Theorem.** For absolute constants a,b>0 and all sufficiently large X,

    Y(floor(aX/log X)) ≤ C(X) ≤ Y(ceil(bX(log X)²)).

Hence C and Y have exactly the same lower and upper logarithmic growth exponents. In particular the subpower bound Y(X)≤X^(1+o(1)) is equivalent to C(X)≤X^(1+o(1)). A stronger equivalent criterion, in terms of exponential collision probabilities on the full wheel, is given below.

## How a large atom restricts its survivor stock

For a feasible word D let T be the number of ones and let f_p be the fraction of the p classes missed by its sites. Each phase producing the word has all its forbidden residues among these missing classes, so Pr(D)≤∏f_p. For T>0 Parseval gives

    ∑_{a=1}^{p−1}|∑_{n∈D}exp(2πian/p)|²
      =p∑_{r mod p} (|D_r|−T/p)² ≥ f_p T².

The reduced fractions a/p are all at mutual circular distance ≥1/X². The classical additive large sieve applied to the indicator of D upper-bounds the sum over all these fractions by (H+X²)T. Therefore, by the arithmetic-geometric mean inequality,

    Pr(D) ≤ ((H+X²)/(N T))^N,
    T ≤ (H+X²) exp(m(H,X)/N) / N      on a largest atom.

The survivor-count conclusion holds trivially also for the empty word. The inequality applies to each particular word and uses no independence of survival between sites. See [Montgomery and Vaughan on the large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).

## A cap at H=X² and the comparison

For H=X², every phase has T≫H loglog H/(log H)². To obtain this uniform estimate, extend the phase to z=(1/4)√H log H≥X. The interval length floor(z²/log²z) is comparable to H and at most H. On this subinterval the lower bound follows from [OpenAI, A quadratic bound for Jacobsthal's function, Theorem 1.2](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf); discarding the extra sieving conditions can only increase the number in the original phase. In particular m(X²,X)≥N(log N−O(loglog X))=(1−o(1))X. Since always m≤log P∼X, C(X)<X² eventually. More generally the same argument at every H and every X≤(1/4)√H log H, when X≥H^ε for a fixed ε>0, yields

    m(H,X) = θ(X)−O_ε(π(X)loglog H).

Indeed T≫H/polylog H uniformly in X in this range, and H+X²≪H(log H)². Thus every Rényi entropy, including order infinity, has the full leading term θ(X). The cited uniform survivor theorem is a paper input; our own finite calculations do not prove it.

For the lower comparison choose small a so θ(floor(aX/log X))≤π(X). At H=Y(floor(aX/log X)), requiring just one maximizing phase through the small cutoff already guarantees the empty word. Its log cost is no greater than N. For the upper comparison use H=C(X)<X². Any largest atom then has T≪X log X, by the bound above. Take one phase producing that word and leave its old rows fixed. Assign one different fresh prime to each of the T survivors using primes from (X,bX(log X)²]; there are enough by the prime number theorem with large fixed b. The interval is now covered entirely. The lower and upper cutoffs differ from X by polylogarithmic factors, and their integer parts run on eventually comparable geometric scales. More explicitly, monotonicity of Y and choices X≈y(log y) and X≈y/(log y)² transfer any extremizing subsequence at y in both directions, with log X/log y→1. This establishes the liminf and limsup equalities even when Y has jumps.

## Characterization by collisions

Write β=limsup log(1+Y(x))/log x. The known bounds give 1≤β≤2. For 1≤α≤2 and H=floor(X^α),

    liminf m(H,X)/X ≥ max(0, α/β−1).

Let δ be the liminf on the left and choose a subsequence attaining it. The large-atom bound gives T≤X^(1+δ+o(1)), since N∼X/log X and H≤X². Some assigned phase has that stock. Choosing T different larger primes requires a cutoff at most X^(1+δ+o(1)) by the prime number theorem; this includes δ=0, where the extra logarithms are harmless. Thus α≤β(1+δ). Every α>2 has m(floor(X^α),X)/X→1 already by monotonicity and the cap above.

Conversely for 0<α<β choose v→∞ along a subsequence with Y(v)≥v^(α+η) for fixed η>0. Take X=floor(v log v). Then H=floor(X^α)≤Y(v). Prescribing just the low phase through v ensures an empty output for that whole window, giving m(H,X)≤θ(v)=o(X). Thus β is exactly the lower endpoint of powers α at which this normalized min-entropy has positive lower limit. The endpoint α=β itself can be undecided by these arguments.

For two independent uniform CRT shifts u and v mod P let Q(H,X) be the probability that the two coprime indicators agree at all H sites. Then

    exp(−2m(H,X)) ≤ Q(H,X) = ∑_D Pr(D)² ≤ exp(−m(H,X)).

Consequently the Erdős 687(iii) growth assertion Y(X)≤X^(1+o(1)) is equivalent to the following: for every ε>0 there exists c_ε>0 such that Q(floor(X^(1+ε)),X)≤exp(−c_ε X) for all sufficiently large X. Under that assertion one may take every fixed c_ε<min(ε,1) by the quantitative lower bound. A positive result at a single fixed ε would yield a corresponding upper bound on the growth exponent. The exact threshold formulation uses true independent full-wheel translations, and checks equality of the complete word rather than testing whether either word is empty. More generally m≤Ent_η≤ηm/(η−1) for every fixed η>1, so the same positivity characterization applies to these Rényi orders. This reduces the growth question to anti-concentration; proving the required anti-concentration remains open.

## Full finite census

The program retains every binary prefix represented at least ceil(P exp(−N)) times. A discarded prefix has no qualifying descendant. It reports the exact last level with a qualifying prefix, a maximizing word there, and the maximum size of any child of a retained prefix at the next level. It also checks each reported word's true survivor count and compatible class bound. Hexadecimal words use the first observation as the least significant bit.

| X | Exact C(X) | Required multiplicity | Largest at C | Largest next child from retained parents |
|---|---:|---:|---:|---:|
| 2 | unbounded | 1 | — | — |
| 3 | unbounded | 1 | — | — |
| 5 | 13 | 2 | 2 | 1 |
| 7 | 21 | 4 | 4 | 3 |
| 11 | 23 | 16 | 18 | 15 |
| 13 | 27 | 75 | 105 | 66 |
| 17 | 33 | 466 | 616 | 426 |
| 19 | 41 | 3254 | 3300 | 2250 |

The cutoff-19 census starts with every one of the 9,699,690 CRT phases. The finite comparisons use natural logarithms and the executable threshold ceil(P exp(−π(X))); none of their arguments is close to an integer rounding ambiguity. See [check-large-atoms.cjs](check-large-atoms.cjs) and [large-atoms-replay.json](large-atoms-replay.json). W383 separately checked the large-sieve implication, the uniform stock at H=X², and the exponent in the fresh-prime completion. This is an independently reproducible integer computation accompanying the paper deduction.
