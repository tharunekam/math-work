# An unrestricted-prime lower bound for modular obstructions to A154258

The completed finite computation excludes **24 arbitrary odd primes on each input parity**. Consequently a covering modulus requires at least **25 distinct odd prime factors**. Its odd radical is at least 116431182179248680450031658440253681535, the product of the odd primes from 3 through 101. This is a bound on the modulus. The root theorem still quantifies over every input integer.

| Input parity | Distinct shifts through $10^{13}$ | Explicit primes retained | Search nodes | Capacity prunes |
|---|---:|---:|---:|---:|
| Even | 830 | 231 | 12,336,450 | 11,667,733 |
| Odd  | 840 | 230 | 10,623,393 | 10,031,895 |

A modular cover must assign one residue to each odd prime so that it covers every admissible Fibonacci shift appropriate to the chosen input parity. The completed searches in `receipt.json` bound the number of distinct odd primes such a cover requires. Each parity was searched separately. The bound applies to odd primes of any size, with arbitrary residues selected independently. It concerns the prime factors of the modulus, so increasing a prime's exponent does not create an additional residue choice modulo that prime.

## Finite search and soundness

For each height, both programs enumerate all distinct shifts $u=F_s+F_t^2$ with $s,t>1$, at least one Fibonacci term odd, and $u$ of the opposite parity to the input. An obstruction for the infinite Fibonacci sequences must cover this finite subset. A prime $q$ can cover only shifts in one common residue class modulo $q$.

The parameter 'fallback' is the integer $F$. A free slot is permitted to cover any $F$ shifts. This enlarges the set of covers. Every prime that can cover more than $F$ terms must divide a nonzero difference of two witness shifts. The reference search factors every pair difference. The wider search partitions the sorted shifts into $F$ consecutive buckets. A class hitting more than $F$ shifts necessarily has two in one bucket, so within-bucket differences suffice. Their odd prime factors are enumerated completely by trial division. For each factor, all full-set residue classes of size greater than $F$ are retained. The program guards the squared-term bound by division before multiplication, and uses 64-bit arithmetic for the stated heights.

Given an active subset of uncovered shifts and $k$ remaining slots, each explicit prime contributes a maximum marginal gain above $F$. If $kF$ plus the largest $k$ such gains falls short of the active cardinality, the branch is impossible. Otherwise branch on a prime of highest capacity. Skip the prime, or remove each of its classes that currently hits more than $F$ shifts, spending one slot. The skipped branch also permits that prime's smaller classes to be simulated by free slots. Once a class hits at most $F$ active shifts, subsequent removals cannot increase its size. If at most $kF$ shifts remain the relaxation succeeds. An exhaustive negative result therefore excludes genuine covers.

A residue class modulo any integer with fewer odd prime factors than the bound has an admissible shift leaving a residual coprime to twice the modulus after refining to a fixed input parity. Dirichlet's theorem produces arbitrarily large odd prime residuals for such a shift. This argument concerns infinitely many represented inputs in every such residue class. The universal representation conjecture remains open.

## Reproduction

Compile either checker using the flags in the receipt. Apply the exact arguments listed for the selected parity and budget. Recompute the independent small-instance regression and aggregate receipt with the commands below.

```sh
c++ -std=c++20 -O3 -march=native cover512.cpp -o /tmp/w47-cover512
c++ -std=c++20 -O3 -march=native wide.cpp -o /tmp/w47-cover-wide
python3 validate.py /tmp/w47-cover-wide
python3 receipt.py
```

The Python validator bypasses difference factorization. It enumerates all odd primes through the shift width, constructs every relevant residue class and checks the relaxation by a direct fixed-order recursion, with no marginal-capacity pruning. It compares 54 instances including both feasible and infeasible cases. These files record a reproducible C++ finite search. They contain no new Lean claim about the root conjecture.

Combining the count with the independent exclusion of primes up through 293 in ../lifting/contiguous-293.json raises the lower bound on the odd radical to **353904682465637078199601179615424556745**. Its minimizing factors are the first 24 odd primes, 3 through 97, together with 307. The unbounded-input progression criterion then gives the same lower bound on the step of any full arithmetic progression of counterexamples. See radical.py and radical.json.
