# Erdős 687(i) at the critical half-density example

For the primes in classes 2 and 3 modulo five, the centered affine construction gives a lower slope of $2/5$. Replacing selected rows raises the slope first to $30667/72700$ by a second-moment estimate, then to $11/25$ by matching almost every prime in a suitable interval, and finally strictly above $11/25$ through a separate four-prime replacement. The last improvement is by a positive constant whose numerical value has not been estimated.

| Result | Evidence |
| --- | --- |
| The centered interval of $2N+1$ indices works at cutoff $5N+2$ | [Finite construction and subgroup criterion](CenteredFive.md) |
| First explicit improved coefficient $30667/72700$ | [Prime systems, singular factors, ranks, matching and real integrals](FiveSwitch.md) |
| Coefficient $11/25$ | [Degree concentration and disjoint representatives](SwitchSaturation.md) |
| A strictly larger coefficient | [Second replacement and separation by congruences](SecondSwitch.md) |
| Reproduction of the four matrix/rank and local-factor calculations | [Exact Python verifier](verify_five_switch.py) and [its raw output](five-switch-audit.json) |
| Concrete cutoff 100,000, covering 41,999 sites with the allowed prime rows | [Construction and verifier](five_example.py) and [receipt](five-example-100000.json) |

The asymptotic arguments invoke the published unconditional prime-forms theorem of Green and Tao, classical sieve bounds, and, for the two strongest bounds, the Aharoni–Haxell theorem. The finite-field checks and finite example test individual calculations. The unrestricted growth order of $Y$, required in the original problem, is still open.
