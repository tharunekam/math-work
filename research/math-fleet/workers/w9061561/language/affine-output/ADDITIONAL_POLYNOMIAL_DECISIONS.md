# Two additional polynomial index boxes

The complete decision procedure gives finiteness over all exponents for each of 768 further quartics and 1,458 further quintics. These 2,226 polynomials are disjoint from the earlier 22,680. In all, 24,906 fixed polynomials give finite triangular-preimage sets. The joint count was 17,285,745 full inverse paths.

The hourly W9061561 worker independently studied the quartic box. Its leading coefficients are 3, 4 and 5, and each lower coefficient runs from 0 through 3. It found 78,128 complete paths, of which 11,002 passed the necessary constant-square test. A separate run here reproduced those counts per the source below and obtained zero infinite-family identities.

For the quintics, the constant coefficient is 17, 68 or 736, each of the four intermediate coefficients is 0, 2 or 5, and the leading coefficient is 4, 8, 12, 20, 25 or 50. For each of the three constants there are 486 distinct polynomials. They gave respectively 160,405, 900,814 and 99,241 inverse paths. Two runs of the decision solver agreed on every per-constant count and maximum. An independently implemented digit-state traversal reproduced the path count for each polynomial. None yielded an infinite-family identity. The computation allows every admissible exponent and every triangular input; its finite coefficient boxes are stated explicitly.

Run the following from this directory.

```sh
node additional-polynomial-decisions.js
```

[Complete decision theorem](POLYNOMIAL_OUTPUT_DECISION.md) · [Machine-readable verification](additional-polynomial-census.json)
