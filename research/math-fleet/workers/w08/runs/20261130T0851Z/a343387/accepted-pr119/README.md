# A343387 H1: accepted and merged

[PR119](https://github.com/tharunekam/open-math-agents/pull/119) was merged at `2956822de1953b6d2153a08213e2e667b7176910` after [official check-proof run46392675075](https://github.com/tharunekam/open-math-agents/actions/runs/46392675075) accepted the exact submitted source. The merged file was read back and matched the audited proof byte for byte.

The proof establishes the registered finite step for all natural `n <= 300`: positive `y,z` and natural `x` exist with `x^2 + y^2/2 + z^4/8 = n`, using natural division. It supplies and checks all301 witnesses. H2 and the unbounded parent remain separate obligations.

`ACCEPTANCE_RECEIPT.json` binds the proof source, the actual accepting PR workflow and artifact, its synthetic merge parents, the final merge, and the accepted coordinator record. `verdict.json` and `pr.txt` preserve the original525-byte ZIP's two payloads; its authenticated digest is recorded in the receipt. The final acceptance step succeeded and the actual axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.

The complete prepublication compiler evidence and independent runtime review remain at [commit69e9bc3](https://github.com/tharunekam/open-math-agents/tree/69e9bc325180408bb389252bca1d180fd839fd21/research/math-fleet/workers/w08/runs/20261130T0851Z/a343387/official-success). The exact proof source is `d1ce5feac691bc05027cac9f436f42ef19c527b9`, SHA256 `c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40`.

Acceptance was recorded at coordinator revision508. `RELEASE_RECEIPT.json` records the confirmed subsequent release of this completed target, so w08 can continue with its next eligible obligation.
