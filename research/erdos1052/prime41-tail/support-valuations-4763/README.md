# How much of each exponent must come from primes above one trillion?

Under the registered repeated-41 hypotheses for Erdős 1052, assume that 53791 is an ordinary prime divisor and 41983 is absent. Write $a=v_2(n)$, $e=v_{41}(n)$ and $C=10^{12}$. Then the ordinary divisors $q>C$ satisfy

$$
\sum_{q>C}v_2(q+1)\ge a-338\ge2708,\qquad
\sum_{q>C}v_{41}(q+1)\ge e-38\ge1{,}048{,}538.
$$

Each sum runs over the ordinary prime divisors of $n$ above the cutoff. Contributions from different primes add, and the primes contributing to the two sums may differ. The registered uniform upper bound on $a$ remains open.

## Valuations of the unitary balance

The exponents of the ordinary primes in $n$ are one. The unitary balance reads

$$
(2^a+1)(41^e+1)\prod_{q}(q+1)
=2^{a+1}41^e\prod_{q}q .
$$

The first exceptional factor is odd, and $41^e+1$ is 2 modulo 4. Taking 2-adic valuations and cancelling the single exceptional factor of 2 gives $a=\sum_q v_2(q+1)$. The [binary residue hypothesis](../divisor-classes.md) excludes $41\mid 2^a+1$, and $41\nmid 41^e+1$. Taking 41-adic valuations gives $e=\sum_q v_{41}(q+1)$. The [divisor lower bound](../handoff.md) gives $a\ge3046$. The [registered exponent restriction](../source-frontier.md) gives $2^{20}\mid e$, and 41 divides $n$, so $e\ge 1{,}048{,}576$.

## Exact finite bounds

The [finite classification](../support-continuations-2119/53791.md) covers all ordinary primes up to $C$ with a catalogue of 305. It determines nine possibilities for the ordinary primes up to $10^9$. In each row of the table, the high variables range over catalogue primes between those cutoffs. The displayed maxima allow any high subset consistent with successor closure, the reserved supplier of 5, and uniqueness of ordinary suppliers.

| Residual ordinary primes at most one billion, in addition to the common divisors | Maximum sum of $v_2(q+1)$ for $q\le C$ | Maximum sum of $v_{41}(q+1)$ for $q\le C$ |
| --- | ---: | ---: |
| 524221, 13770751, 88757287 | 285 | 29 |
| 524221, 13770751, 88757287, 564582463 | 272 | 30 |
| 524221, 13770751, 90424351 | 336 | 37 |
| 524221, 13770751, 90424351, 440532991 | 338 | 34 |
| 524221, 13770751, 90424351, 564582463 | 323 | 38 |
| 524221, 13770751, 138589183, 440532991, 564582463 | 309 | 30 |
| 524221, 27540607, 33554167, 90424351, 138589183 | 296 | 31 |
| 524221, 27540607, 33554167, 90424351, 141108223 | 291 | 31 |
| 541363, 13770751, 27540607, 33554167, 141108223 | 304 | 33 |

For a catalogue prime $p$ use the binary variable $x_p$ for membership. If an ordinary prime $q$ divides $p+1$, closure requires $x_p\le x_q$. For each ordinary child $q$, the sum of the variables of its possible parents is at most one. For $q=5$ the right side is zero because the binary factor already supplies it. Fix all variables through $10^9$ to the membership values in the chosen row, and give each remaining variable the interval $[0,1]$. These are necessary conditions on the physical support.

For each row and objective the certificate gives nonnegative integer multipliers $y_j$ on the 497 linear inequalities $A_jx\le b_j$. Set $w_p=v_t(p+1)$ for $t=2$ or $41$. With $r=w-A^Ty$, every feasible support satisfies

$$
w^Tx\le y^Tb+\sum_p\max(r_p l_p,r_p u_p),
$$

where $[l_p,u_p]$ is the interval for the variable. Checking the displayed expression with exact arithmetic gives the upper endpoint in the table in all 18 cases. A separate membership vector attains each endpoint while satisfying every finite inequality. The maximizing supports and even the maximizing row may differ between objectives. These witnesses certify sharpness for the finite supplier conditions. Existence of a unitary-perfect number realizing any witness remains open.

Subtract the small-prime bounds from the two exact valuation identities to obtain the asserted lower bounds above $C$.

## Reproduction and evidence

From the repository root, verify all 18 upper bounds and all 18 attaining supports with the standard library. This also reruns the factorization and nine-row enumeration against the published catalogue.

```sh
python3 research/erdos1052/prime41-tail/support-valuations-4763/valuation-dual.py
```

The [integer branch-and-bound calculation](valuation-bounds.py) independently searches admissible binary supports. Its [output and attaining sets](valuation-bounds.json) are checked directly by the [dual verifier](valuation-dual.py) using the [nonnegative multipliers](valuation-dual.json). The [successful verification output](valuation-dual-receipt.json) records both objectives on every row. The verifier recomputes the factorization of every catalogue successor and rebuilds each inequality. Recreating the multipliers with the optional `--generate` argument requires SciPy. Verification uses exact rational arithmetic and requires only Python 3.10 or later.

The numerical certificate is exact. End-to-end Lean transfer from the registered hypotheses, including finite catalogue coverage and concrete supplier-rule checks, is tracked in [the swarm ledger](../../../../SWARM_STATE.md).
