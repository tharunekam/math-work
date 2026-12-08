# Seven positive Fibonacci shifts at small steps

For a positive Fibonacci shift, both indices are at least two and its value is $F_s+F_t^2$. The geometric rectangle theorem shows that a hypothetical seven-term progression with $1\le d\le30{,}000{,}000$ admits witnesses with $2\le s\le90$ and $2\le t\le45$. These 3,916 index pairs give 3,827 different integers.

Reduce these integers modulo $M=50{,}849$ and call the set of 3,688 resulting classes $R$. Each $k=1,\ldots,6$ is invertible modulo $M$. The six bit masks record the sets $k^{-1}R$, repeated across two periods. For a possible first value $x$, shift the $k$-th mask by $k^{-1}x\bmod M$ and intersect the six windows. If all seven terms are represented, the bit at $d\bmod M$ belongs to this intersection. Over all 3,688 starting residues, there are exactly 34 nonzero start/step pairs, with at most one exceptional nonzero step for any given starting residue.

For each of the 3,827 actual first values, test the possible second values in its own residue class and the exceptional second class when it exists. The 4,157 comparisons show that each second value is at most the first or exceeds it by more than 30 million. The kernel proof checks the individual shift table, intersections and comparisons. A separate arithmetic proof in `PositiveMaskSound.lean` derives the contradiction from these checked predicates.

The standalone rebuild uses the pinned formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. Run the command below from the `modular-small` directory after installing those dependencies.

```sh
python check.py --math-work /path/to/math-work --formal /path/to/formal-conjectures --out /path/to/check-output
```

The generator emits six bounded checks per Fibonacci row. The final declarations are `A154258.MaximumCommonPrime.Positive.no_seven_through_thirty_million` for all positive shifts and `A154258.MaximumCommonPrime.Small.no_seven_through_thirty_million` for the original parity-eligible shifts. The latter follows by retaining the two index lower bounds from eligibility.

Pass `--grouped-rows` to check all six independent slice declarations and their row theorem within one Lean process per row. The same proof predicates, kernel reductions and printed axiom declarations apply in both modes.
