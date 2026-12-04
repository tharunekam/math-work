# Totient windows

The program streams Euler’s totient on an inclusive interval, or scans for consecutive equal values of a configurable sequence. For a nonempty period of positive integers $D_0,\ldots,D_{s-1}$, the sequence it evaluates is

$$
F(n)=\frac{\varphi(n)\,\varphi(n+1)\,\varphi(n+2)}{D_{n\bmod s}}.
$$

The period is indexed by the **absolute start** $n$. Every quotient must be an integer. An application that identifies $F$ with another sequence needs a separate mathematical justification for its chosen period.

## Build and use

The tool requires a 64-bit host and a C++17 compiler supporting unsigned 128-bit integers. It uses only the standard library.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion -Werror main.cpp -o totient-window
./totient-window phi 0 12
./totient-window scan 3 150 --denominators 4,8,1,2,4 --min-run 2 --emit-values
```

The last command uses a synthetic period. For a later application, provide its independently justified parameters and inclusive endpoints.

```sh
./totient-window scan "$FIRST" "$LAST" --denominators "$DENOMINATORS" \
    --min-run "$MIN_RUN" --method segmented --segment-size 262144
```

- `phi FIRST LAST` emits tab-separated `n φ(n)`, including `φ(0)=0` and `φ(1)=1`.
- `scan` computes values at all starts from `FIRST` through `LAST`. The largest index sent to the sieve is `LAST+2`. The minimum reported run length defaults to 2.
- Standard output contains `run FIRST LENGTH VALUE` records with tab separators. Each record represents one maximal equal run within the requested interval. `--emit-values` additionally emits `value START VALUE` for each start.
- Standard error reports the interval, number of values and number of qualifying runs after a completed scan. On a nonintegral quotient or arithmetic overflow it reports the first offending start and exits nonzero. Earlier output is a partial scan. Keep both the exit status and completion record when recording a negative search.
- Internal segment boundaries preserve the sliding window and current run. Independent command invocations clip runs at their endpoints. To find every run of length at least $K$ across separately scheduled ranges, overlap adjacent ranges by at least $K-1$ starts and combine overlapping or adjacent reports with the same value.

## Arithmetic and memory

The segmented sieve maintains a residual integer and a totient accumulator for each index in the current segment. For each prime through the square root of the segment’s endpoint, it applies the Euler-product factor once at each multiple and removes all copies of that prime from the residual. A residual greater than one contributes the final prime. All blocks share the base primes through the square root of the maximum requested index. The square-root endpoint is corrected with exact integer comparisons.

The default segment has 262,144 entries. Its two reusable arrays occupy at most 2 MiB through $2^{32}-1$, or 4 MiB for larger indices. Additional memory holds the base-prime sieve and prime list. At very large endpoints the base-prime calculation can dominate even for a short interval. A narrow range near the largest unsigned 64-bit index would still require primes up to nearly $2^{32}$.

`--method dense` uses a linear totient sieve of the entire prefix through the final required index. It costs four bytes per prefix index plus the prime list, and accepts final indices below $2^{32}$. It is useful for a modest prefix. The segmented method avoids storing or sieving that prefix when the requested interval starts much later.

Every product of two unsigned 64-bit factors fits in 128 bits. The scanner checks the third multiplication, cancels the denominator with GCDs first if the raw numerator is too large, and checks the reduced product against the 128-bit limit. It rejects a quotient that cannot be represented and a requested scan whose final index would wrap. Reported values are exact decimal integers.

## Validation and timing

```sh
python3 verify.py
```

The verifier builds temporary binaries locally and checks both sieves against direct trial factorization. The small range is also checked by counting coprime residues. Fixtures cover zero and one, prime-square boundaries, tiny segments, entry and exit of runs, a shift in the denominator period, indices crossing $2^{32}$, and a short interval near $10^{12}$. Python arbitrary-precision arithmetic supplies the product oracle, including the exact maximum 128-bit value, overflow, cross-factor cancellation and nonintegral division.

`TotientReference.lean` separately proves the first 33 reference values by kernel reduction of `Nat.totient`. To reproduce that check in an existing Mathlib environment, run `lake env lean /path/to/TotientReference.lean`. The recorded run used Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

On this host, three generic scans of 2,000,000 starts gave median throughput of **33.9 million starts/s** segmented and **40.6 million starts/s** dense. The synthetic denominator period was `4,8,1,2,4`, no per-start values were printed, and timing included process startup. The measurements used a small prefix. Range, output volume, available memory and machine load can change throughput. Exact timing samples and validation counts are in [verification.json](verification.json).
