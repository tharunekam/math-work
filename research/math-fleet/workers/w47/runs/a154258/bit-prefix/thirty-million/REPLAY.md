# Replaying the bounded Fibonacci contribution

For an integer $n$, the representation uses an odd prime $p$ and indices $s,t>1$, with $F_s$ or $F_t$ odd and $n=p+F_s+F_t^2$. The budget bounds $F_s+F_t^2$.

Linux Lean 4.33.1 verified the original representation for every input from 5 through 30,000,000. The released terminal theorem joins 299 interval certificates with the earlier range, and a second native Windows run checked the same endpoint. [Thirty-million release and source hashes](complete-release.json) · [Windows kernel replay](https://github.com/tharunekam/math-work/actions/runs/48179922468/job/147879806439) · [Earlier 5,004,000 checkpoint](https://github.com/tharunekam/math-work/blob/307f00f744d443544c949572c263feb0b5aca087/research/math-fleet/workers/w47/runs/a154258/bit-prefix/thirty-million/mathlib/pinned-original-through-5004000-and-sharp-budget.json)

At $n=17,582,216$, a budget works exactly when it is at least 196,443. The attaining equation is $17,385,773+196,418+5^2=17,582,216$, with indices 27 and 5. The proof of the lower bound also allows both Fibonacci numbers to be even. Monotonicity reduces any proposed smaller contribution to indices $s<28$ and $t<15$. A kernel-checked table supplies a proper divisor of each putative prime residual in that finite rectangle. The upper bound uses an independently checked prime bit for 17,385,773. [Lower-bound sources](https://github.com/tharunekam/math-work/commit/316ac05ff64175f9641268383b7d8b2f1c5648de) · [Attainment](https://github.com/tharunekam/math-work/commit/7ba8feee6599b85062ca82a659c13b71fb238efe)

## Certifying an interval

The generator produces a bitset for primes relative to an origin and a single table of 277 eligible Fibonacci contributions. Lean checks every marked integer by excluding small divisors. A translated periodic bit mask checks an entire divisor at once. The `no_small_factor` theorem shows why the finite wheel covers each possible small factor. The square bound then turns a marked bit into the ordinary prime factorization criterion. Each source row separately verifies its two indices, Fibonacci values, parity and maximal contribution.

The bitwise union of translates records which target inputs can use at least one marked prime. The reflection theorem extracts an actual shift, its original indices, and the corresponding prime from a set bit. The `OriginalBounded` adapter exposes the ordinary Mathlib predicates. Adjacent closed intervals join at consecutive integer endpoints.

The deterministic 30-million census found one last uncovered input before the 196,443 shift was admitted. The full sharp formal statement requires all 299 segment receipts and the final `uniform_30000000` theorem. Individual terminal or interior certificates leave that obligation open. [Numerical census](https://github.com/tharunekam/math-work/commit/62790b63ae0e830208dcf294b9e2eef0943de029)

## Stock replay

The runner uses the formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The baseline tree is `34948af6104500fd4fb7d50ffd96ea2f1842cd48`. Its 250 source digests come from the independently verified four-million three-witness receipt. The runner checks those hashes and orders the modules by their actual imports. The source `GeometricMask.lean` lives under `prime-mask`.

From a directory containing the three checkouts, run the following command with the formal project's pinned Elan and Lake toolchain installed.

```sh
python -X utf8 proof/research/math-fleet/workers/w47/runs/a154258/bit-prefix/thirty-million/stock_replay.py \
  --proof proof --baseline baseline --formal formal --results results
```

The proof checkout for the independent run is `9e0a9b684c5b6cf8df17aa5679178dd8df9f01e4`. Output includes per-module source digests, compiler commands, process exit codes and complete compiler text. The target file for the finished sharp original statement is `results/runner/public-receipts/OriginalThrough30000000Sharp.json`. The native replay uses the recorded sources and all imports of the 250-module baseline. Its independent run is [48179922468](https://github.com/tharunekam/math-work/actions/runs/48179922468).

Every fixed finite budget also fails on arbitrarily long intervals arbitrarily far out. A multiple of a sufficiently large factorial supplies a proper divisor for every candidate residual in an entire window. The unrestricted Sun theorem on all $n\ge5$ remains open. [Original-predicate proof](https://github.com/tharunekam/math-work/commit/9901d22fb0b6f8c301b98e8f106476269c096983)
