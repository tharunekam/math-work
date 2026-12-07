# Independent outer-pair replay through denominator 10¹²

For the six-root strip with original columns (2,9,33) and (15,16,34), a new rational third column x/q,y/q,z/q in increasing order must satisfy y³−x³=721q³ and z³−x³=35929q³. This audit tests every positive outer pair on the two supplied candidate-denominator classes through q=10¹². The finite class in this replay has Eisenstein factors (16−15ω,34−15ω,17−8ω) and gcd(y,z)=2; the infinity class has all three factors 1−ω and gcd(y,z)=1. The mathematical justification that these lists suffice for those two classes comes from the separate simultaneous descent and split-prime classification. This replay does not address the sufficiency of the filtering rules separately or the remaining finite twist.

Run with Node.js in this directory.

    node outer_audit.js > replay.json
    cmp replay.json outer_audit.json

The supplied candidate generator was independently reconstructed by the descent reviewer. The outer-pair computation was implemented separately, using all admissible divisors with no split-prime or square-residue filters. The increasing candidate lists have these SHA-256 digests when serialized as decimal integers, one per line including the final newline.

| Class | Denominators | SHA-256 |
|---|---:|---|
| Finite, gcd(y,z)=2 | 719 | fc3e491ab90501a3628ccfaad4a7513e71e1485e049257da4cf403cf891095a9 |
| Infinity | 5,587 | 1bfb17383cf0d26f032031814d8b6dce077be1e7a7d2bd2e04c27fa83e05e546 |

For each q, factor G=35929q³. If h=z−x, then h divides G and h³<G by x>0. Conversely 3(2x+h)²=4G/h−h²; its square root and parity recover x,z. Every divisor in the stated interval was tested. For each recovered pair the implementation checked z³−x³=G and tested x³+721q³ for being a cube. All root decisions use BigInt, using floating point only to choose an initial approximation, followed by integer Newton correction and exact bracketing. The verifier also checks that both old columns are recovered at every q.

| Class | Divisors checked | Integral square tests | Positive outer pairs | Old complete columns | Other pairs | New complete columns |
|---|---:|---:|---:|---:|---:|---:|
| Finite, gcd(y,z)=2 | 360,875 | 276,436 | 1,440 | 1,438 | 2 | 0 |
| Infinity | 61,488,227 | 34,569,938 | 11,197 | 11,174 | 23 | 0 |
| Total | 61,849,102 | 34,846,374 | 12,637 | 12,612 | 25 | 0 |

All 25 other presentations reduce to the one outer pair (3123/37,3184/37). Its middle entry would have cube (3123³+721·37³)/37³; the numerator is not a cube. No complete new column was found on the enumerated denominators. The unbounded nine-cube problem remains open.

Source SHA-256: 44cb8d0fd63b0e9b3916778e75aa81219c3b3e390a0e2ce6920a2af5ab75f228. Receipt SHA-256: 2959124771879c02c7441eeb1d9d518ffd661d93298daed46447051513c60a75.
