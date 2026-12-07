# Prime roots through two million

For every prime root `m` from 23 through 2,000,000, the witness table gives indices `i,j > 1` and an odd prime `p` with
`p + F_i + F_j² = m² + 2` and `(m−1)² < p < m²`.
Both Fibonacci values are odd. The 148,925 prime residuals are distinct because the preceding-square intervals of different roots are disjoint. They range from 521 to 3,999,972,000,029.

The table contains two base64-alphabet digits per successive prime root. Each digit is its Fibonacci index, counting from `A = 0`. Whitespace separates lines. The lower endpoint is inclusive and the last prime root is 1,999,993.

## Numerical verification

Run the following from this directory.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror check-trial.cpp -o /tmp/adjacent-prime-trial
/tmp/adjacent-prime-trial index-pairs.txt
python3 check-lucas.py
```

The first program exhausts every prime divisor through each residual's square root. It performs 11,090,444,750 divisor tests. The second verifies every complete factorization of `p−1` and the modular powers for the Lucas primality criterion, proceeding in increasing prime order through 288,763 certificates and 25 initial primes. Both also reconstruct the original Fibonacci equation and the bounds on the prime. Their recorded results are in `trial-receipt.json` and `lucas-receipt.json`.

## Lean source generation

The work repository's `analysis/prime-square-sieve/kernel/SquareCertificate.lean` supplies the kernel-checked Lucas checker. The seven-prime run supplies its dependency `PrattCore.lean`. The adjacent-window checker extends this same certificate with the two strict inequalities.

From the pinned Lean project, set `DATA` to this directory, `PRATT` to the source path for `PrattCore.lean`, and `CORE` to the source path for `SquareCertificate.lean`.

```sh
python3 "$DATA/kernel/generate-strip.py" /tmp/adjacent-square-sources --adjacent --data-dir "$DATA"
lake env python3 "$DATA/kernel/check-strip.py" /tmp/adjacent-square-sources /tmp/adjacent-square-build --pratt "$PRATT" --core "$CORE" --mathlib "$PWD/.lake/packages/mathlib" --jobs 2
```

The default adjacent batch emits 1,062 modules. The source manifest SHA256 is `50ed834fcbfadf770ec1a583f3900ce684a21d30c5adc4f78ba2398a09eed095`. The checker writes the exit code, complete Lean stdout, input hashes, compiler version, Mathlib commit and compiled object hash for each module. A completed aggregate check writes `strip-receipt.json` in the build directory.

For a short run, set `--stop 151` when generating the sources. The separately saved `AdjacentFirst128Roots.lean` combines those 27 prime-root witnesses and 61 prime declarations into one module.

At the prime root 197, pinning either Fibonacci value to one fails across the entire residual range. The actual representation is `38811 = 38783 + F_4 + F_5² = 38783 + 3 + 25`. The module `BothIndicesRequired.lean` states both exclusion results and exhibits this witness.
