# Twenty odd multiplier exclusions at level 18

Let n be unitary perfect, with 53 its unique repeated odd prime, and suppose its exponent in n is e = 2^18 t with t odd. The new certificates exclude divisibility of t by each of the following integers.

9, 19, 73, 107, 109, 113, 127, 137, 139, 163, 173, 191, 193, 197, 223, 227, 229, 233, 239, 251.

For a row with divisor d and seed q, q divides 53^(2^18 d)+1. If d divides t then t/d is odd, so q also divides 53^e+1. The unitary-divisor identity forces q to divide n. Each prime on the certified successor paths is odd and different from 53, so it occurs only once. An edge p → s records s dividing p+1. At the end of a path, either a single numerator supplies a square or two distinct numerators supply the same prime. Either alternative contradicts that prime's multiplicity.

For d=9 the seed 7,464,222,720,001 supplies 17. Since 17+1=18, it forces a second factor of 3. For d=19 the path from 1,708,103,565,313 passes through 854,051,782,657, 1,163,558,287 and 2,447, and 9 divides 2,448. These arguments work throughout all four registered level-18 support alternatives.

Together with the [previous W154 exclusions](../../../research/math-fleet/workers/w154/valuation53/odd-parts/ODD-COFACTORS.md), the excluded fraction of positive odd multipliers rises from 51.6503% to 63.6815%. This density counts integer residue classes. The previously excluded divisor 93 shares a factor with 9, so the survival factor for that pair is 1 − 1/9 − 1/93 + 1/279. The other divisors are pairwise coprime to this pair and to each other. Odd multipliers remain, including 1 and 3. The registered target requires a uniform upper bound on the exponent of 2 in n for every remaining case.

## Verification

- [Arithmetic certificate](certificate.json) contains each prime, path, terminal obstruction and recursive Lucas data. The verifier checks the modular powers, primality certificates, every divisibility edge and each terminal claim using exact integers.
- [Core Lean proof](Level18SeedAudit.lean) proves seed divisibility for every odd multiple of each of the twenty exponents. [Pinned compiler, independent kernel, axiom and arithmetic receipt](seed-receipt.json).
- [Unitary-perfect theorem](../../../lemmas/Level18Multiplier.lean) applies the W154 square-path and meeting-path lemmas. [Mathlib replay for the complete theorem](https://github.com/tharunekam/math-work/actions/runs/47989364004). Its outcome is tracked in the branch ledger.

To replay the arithmetic at the repository root, run the existing W154 verifier on each certificate row. Checking rows separately avoids exponential enumeration over coprime density moduli.

```python
import json
import sys
from pathlib import Path

sys.path.insert(0, "research/math-fleet/workers/w154/valuation53/odd-parts")
from verify import verify

packet = json.loads(Path("verification/erdos1052/level18-multiplier/certificate.json").read_bytes())
for row in packet["rows"]:
    verify({**packet, "rows": [row]})
```
