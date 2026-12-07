# Matrix rank on critical diagonal Ramsey graphs

Let R(k,k) be the pinned FormalConjectures diagonal Ramsey number. For k≥4, let G be any red/blue coloring on N=R(k,k)−1 vertices with no monochromatic k-clique. Over every coefficient field, each matrix M that agrees with G's zero–one adjacency off the diagonal satisfies

$$\operatorname{rank}(M)\ge \lfloor k/2\rfloor-1.$$

The diagonal is arbitrary, and the matrix may have different entries in the two orientations. The final theorem uses the ordinary Mathlib definition `Matrix.rank`. The declarations `Erdos77CriticalFieldRank.critical_matrix_rank` and `exists_critical_high_rank` also give the existence of such a critical graph.

More generally, suppose a width-r field factorization makes e errors. The count includes each unordered off-diagonal pair once if either orientation is wrong. For a nonnegative integer s with r+s≤⌊k/2⌋−2, the bounds give

$$N\,2^s < 2e+N.$$

The computation of ordinary-rank coordinates gives a width-r factorization with r=rank(M). The same field edit bound therefore applies to ordinary matrix rank.

## Proof

The integer polynomial P(n,j)=4n³+4jn²+2j²n+j³ satisfies nP(n,j+1)≥(n+1)P(n,j) whenever j≤n. The difference is (n−j)j²+3nj+n+2n². Iteration yields 4(n+1)^n≤11n^n and 4^k k^k≤11^k k!. A finite check for k<25 and the inequality 4·121^k<128^k for k≥25 give 4(k^k)²<8^k(k!)².

It follows that 2·binom(k·2^t,k)<2^binom(k,2) for every 2t+4≤k. The uniform replacement of 4 by 3 already fails at k=7, t=2, where the two sides are 2,368,080 and 2,097,152. Erdős's first-moment argument gives an avoiding graph on k·2^t vertices, and the Ramsey threshold is larger than this order. The source uses the earlier finite-coloring formalization by yidiq7 and W16's transfer to the FormalConjectures definition. [Erdős, 1947](https://doi.org/10.1090/S0002-9904-1947-08785-1) · [Pinned coloring proof](https://github.com/yidiq7/ProbMethodCombinatorics/blob/12a1781f83ae71745f9bf2ca67afb717125508e5/ProbMethodCombinatorics/Ramsey.lean)

For a k-clique avoider, the verified pivot-column count bounds the order of an exact width-r realization by r+(k−1)2^r<k·2^r. Taking t=⌊k/2⌋−2 gives the stated lower bound. For approximate realizations the same argument starts from N²≤(r+(k−1)2^r)(2e+N). The existential theorem also constructs a single graph on exactly k·2^t vertices that forces width greater than t over all fields simultaneously.

## Verification

The native receipt contains the exact compiler commands, source and object hashes, exit codes and named axiom audits. The accompanying JSON preserves complete stdout. The PR workflow rebuilds the original pinned Ramsey definition, regenerates the three prior proof modules from immutable sources, verifies their hashes, and recompiles the whole dependency closure in a fresh object directory.

The prior-input script retains the original finite-coloring proof, exposes the finite declarations used here, and applies the historical one-binder warning fix. Its output is byte-checked before compilation. The compiler is Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`, and FormalConjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The registered Erdős 77 question asks for the limiting value of R(k,k)^(1/k) and remains open.
