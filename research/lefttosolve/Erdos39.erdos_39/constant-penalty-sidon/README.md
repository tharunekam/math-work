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
