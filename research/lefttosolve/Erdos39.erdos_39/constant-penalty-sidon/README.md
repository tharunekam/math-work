# Constant-penalty density bounds for one infinite Sidon set

Let $c=\sqrt{2}-1$. The Lean source gives an explicit construction of one infinite Sidon set and an eventual counting inequality for every rational $a/b<c$. Native verification of the construction and the counting inequality is in progress. Erdős 39 asks for the larger limiting exponent one-half.

For $b>0$ and $a<bc$, the final declaration uses height `max 100000 (120*b^2+1)`. Beyond the associated mixed-radix capacity it gives `N^a ≤ (Set.Icc 1 N ∩ sidonSet).ncard^b` with multiplicative constant one. In particular all nine registered indices 3 through 11 use the same set and the same cutoff. The quadratic cutoff comes from the positive integer $2b^2-(a+b)^2$, which yields $1\le 3b(bc-a)$.

The label exponent at height $k$ is the floor of $cV_k-2$, where $V_k$ is the binary logarithm of the product of the octave primes rounded down. Primes used at the smaller height $s$ lie between its previous label cutoff and its current cutoff. Bounding their product by the primorial makes their number at most twice the current cutoff divided by the previous label length. A nonzero upper collision coefficient forces $V_s\ge L_k$. Combining this observation with the increase of deletion exponents at successive heights removes the remaining factor of the label length from the cumulative deletion budget. The prime supply then needs only eleven bits of reserve.

The accompanying finite tests cover 737,100 prime-window collision budgets, 302,400 height pairs across four volume trajectories and three schedules, and 800 rational stage inequalities. A separate exact calculation tests 752,500 choices of spacing and label rate. Its Lean module bounds the specific empty-row or crude-volume criterion, including the effect of skipping active heights.

## Replay

The `sources` directory contains the full local import closure for the construction and its spacing criterion. The original compiler is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Formal Conjectures is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source manifest records the original Git blobs. With that toolchain and the Formal Conjectures project built, run the following command from this directory.

```sh
GITHUB_SHA="$(git rev-parse HEAD)" python3 verification/check-constant-octave.py sources /path/to/formal-conjectures /tmp/constant-sidon-proof
```

The checker records the source hash, compiler output, exit status, axiom audit and resulting object hash per module. The finite replay outputs are included separately from those formal results.

## Odd prime labels and the one-bit construction

Every coordinate prime is odd, and each eligible label is an odd prime. Extend each of the two coprime modulus lists with 2. This halves both absolute quotient bounds. Simultaneously reversing their signs preserves all prime divisors of the nonzero witness, which allows the upper quotient to be positive. The integer witness bound becomes one eighth of the former estimate. In a replay of 112,740 ordered collisions, 56,370 used each sign. The 945 test rows contained 2,910,316 oriented candidates versus 24,835,352 original signed candidates.

The doubled low modulus gives $V_s+1\le L_k+L_s$. Taking $L_k=\lfloor cV_k-1\rfloor$ and $D_k=\lfloor cV_k-8\rfloor$ now suffices, since the exact rate identity gives $(3+c)(2+c)=7+3c>8$. Every discarded prime is counted, and the weight of all discarded labels through height $K$ is bounded by $8\cdot2^{D_K}$. The seven-bit reserve pays the sixteenfold prime-supply margin exactly. The distinct one-bit construction gives the same rational exponents and improves the stated all-cutoff factor of two. Independent integer-square-root replay covers 393,384 height pairs. The combined native run is [48217719923](https://github.com/tharunekam/math-work/actions/runs/48217719923).

## Exact deficit at the first remaining registered index

Index 12 asks for exponent 5/12. For unlifted volume caps, write L(X)=floor(5X/12)−1, D(X)=L(X)−7, R(X)=5X mod 12 and Q=L(X)+L(Y)−Y−1. If the doubled low modulus fits, the additional row saving S=max(0,2(L(X)+L(Y))−X−D(X)) is exactly characterized by

    84 S = max(0, X − 120 Q − 17 R(X) − 24 R(Y) − 24).

An odd low modulus above one lies strictly above its lower binary endpoint, so Q is at least one. At Q=1 the absolute lower quotient can only be one. At the arithmetic volume pairs X=144+84n, Y=96+60n the required saving is exactly n bits. This identifies the worst case of the counting estimate. It does not assert that the corresponding word collisions occur.

To attain the endpoint exponent itself, a height-dependent label bonus must cover the next-stage capacity and the prime-count denominator. For the stated bounds the least bonus is floor((10k+67+29w+R(X))/12), where w is the stage coding width. The exact two-height identity for upper and lower bonuses P,T adds 204P+288T to the deficit numerator. With the required surviving-prime supply, the Lean theorem gives N^10 ≤ A(N)^24 for every cutoff in the stage. Establishing that supply in the residual rows remains open. Checked 8,345,577 volume pairs, 68,500 endpoint thresholds and 44,850 identities for registered rational rates. [Native run](https://github.com/tharunekam/math-work/actions/runs/48218853764).

## Counting exactly the discarded primes

For a parity-reduced oriented record let w=q u+r v d, with the doubled low and high moduli q,r. Given a large prime divisor a and sign e=±1, the only possible remaining labels are b=d+e w/a and c=a+e r v. Testing these two pairs against the original word equality and prime heights produces the exact set of discarded primes. The new finite union counts each prime once across all records, orientations and smaller heights. It has neither fallback zeros nor multiplicity. If both directions give primes larger than three, then 3 divides both r v and w/a.

Independent residue enumeration compares 64,308 ordered tuples against this reconstruction. A separate test builds actual primitive-root words with q<digit<2q and radix 4q for 15 small prime schedules. Among 4,604,572 oriented records it recovers all 5,566 nontrivial ordered word collisions identified by independent pair-sum enumeration, giving 298 distinct discarded prime owners summed across the schedules. All 339 unordered pair sums among the surviving word sets were distinct within their respective schedules. The new exact finite representation leaves an asymptotic counting problem for the outstanding exponent. [Native verification](https://github.com/tharunekam/math-work/actions/runs/48220068115).

## Retaining a larger Sidon set

Join two large labels by an edge whenever they occupy opposite sides of an original nontrivial word collision. These edges are symmetric, loop-free, and join only labels of the same height. Any independent choice of labels across the separate heights gives Sidon words. One concrete choice removes a label only if it is the larger of the two endpoints of at least one edge. This contains every original survivor and requires checking only the negative completion, since the positive completion has c greater than a.

Across the fifteen explicit mixed-radix schedules, the one-sided rule removes 225 distinct owners versus 298 with the two-sided rule. It retains 156 distinct words across the schedules, compared with 83 previously. All 981 unordered sums of the one-sided survivors were distinct within their respective schedules. [Native run](https://github.com/tharunekam/math-work/actions/runs/48220570768).

## Selecting a heaviest independent color class at each height

A proper coloring of the graph on the two high prime labels in every actual collision gives a single Sidon family by choosing the largest color class separately at each height. The finite pigeonhole bound measures the number of retained labels before taking their words. The proof uses equality of the two high heights and does not require a common color across heights.

On fifteen finite mixed-radix schedules, the 45 cohorts contain 345 candidate words and 521 distinct collision edges. The largest classes of the greedy colorings retain 176 words and 1,193 distinct unordered sums. Exact independent-set search retains 192 words and 1,397 sums. Counts are summed across schedules. These examples establish finite improvements. Quantitative growth at exponent one-half remains open.
