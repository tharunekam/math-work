# Whole numeral substitutions in the weighted-divisor certificates

The emitter now changes decimal bounds and strides only when they are complete numeral tokens. The earlier global string substitution also matched zero runs inside the hexadecimal masks for conductors 331, 667 and 1237. This changed three actual numeric literals in each emitted proof. The stock comparison that exposed the defect is preserved under `../stock/compact-windows-48163465459/`. Its reduction passed, and its finite child failed.

The regenerated outputs at worker commit `4dd2260cd0c55cebd1f8481a556ca8f42da07fd2` use the original 63 conductor masks. The independent Python auditor checks each emitted hexadecimal literal against the pinned `fixture.json` Git blob `e162822112ab0fdbd33f63186889384d7b800bb1`, then verifies every one of its 1,886 congruence and period witness rows. The independent compact lookup replay also checks every one of its 104,241 exceptional inputs, including the 8,181 rows for which the deterministic search found a different valid tuple.

| Source | Bytes | Git blob | Native checker |
| --- | ---: | --- | --- |
| Registered finite child with 66 exceptional inputs | 170,221 | `71865178a3f532f3e83ec2ab9d942be2bc8d41d9` | [Run 48184605531](https://github.com/tharunekam/math-work/actions/runs/48184605531) |
| Registered finite child with 47 in the initial period | 170,218 | `e1f701a717e7056e12cade60bf8c10cc3c54460d` | Numerical replay |
| Compressed extension through 10^20 | 310,346 | `184fa418f29133b654cadd3b5648d4e8dc0e2e86` | [Run 48184605478](https://github.com/tharunekam/math-work/actions/runs/48184605478) |
| Explicit full extension through 10^20 | 858,477 | `cf697bb73b59473d5af2c1733a9c24679cba3998` | Exceeds the stock file-size bound |

The full native Linux proof of all 66 individual arithmetic witnesses is in `../literal66-kernel/`. Its only axiom is `propext`. This covers the terminal cases. The two full-source stock runs above also check the reduction, the finite scan, and the theorem at its registered signature.
