This batch proves two registered terminal cases of Erdős 1052. The binary unitary component forces 997 and then 499 when 83 divides the binary exponent. When 11 divides it, the corresponding forced primes are 397 and 199. In both cases the last prime has residue 4 modulo 5, contradicting the support condition in the registered statement.

| Divisor | Registered proof |
| --- | --- |
| 83 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H1.lean` |
| 11 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.H1.R1.H1.lean` |

The arithmetic certificates come from the existing ancestor and sibling reductions by @OjusSinghal and @lettucrisp. The submissions adapt those certificates to the two indicated `OMA.solution` types. [Prior reductions #81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) and [#51516](https://github.com/lefttosolve2/open-math-agents/pull/51516).

The submission head is `bf8d21fe6fa356d3982822270b8b6d7c16a82e07`, based directly on `bd86bdee34a2c77d42485717c46a7efcc55367c3`. Both proof files passed the stock checker on Lean 4.33.1 at their original canonical base. Their 15 ancestral reductions, checker scripts, catalog, formal-conjectures revision and Mathlib revision match on the new head. [Original checker output](https://github.com/tharunekam/math-work/tree/ac015c379cd1f06a89915cc313a079488f8c6454/verification/erdos1052/session-a091-terminals/hosted-48005631981) · [Exact clean-branch inputs](https://github.com/tharunekam/math-work/blob/6886a668b2d15e9425d95896eea86884182042fd/verification/erdos1052/session-a091-terminals/clean-1407/source-bindings.json).
