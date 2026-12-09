# Local Frobenius proof sources

The worker reuses two W47 sources unchanged and adds `RegisteredFrobeniusAtTwo.lean` to join their results.

| Source | Original research/math-fleet/workers/w47/runs/beal-cm-assist commit | Git blob |
|---|---|---|
| CMLocalTrace.lean | 72bb189d3e7902121b61ba26dcabea82f9accfe4 | b098f9e304b40d4b3bd5043fd53fc916ca134270 |
| FrobeniusQuotient.lean | 731ebeb400112118d15f4a2f6ca09bc89cfb45da | df458e264c383eccd49bb7267fa56fea373dffc4 |

The wrapper uses the registered `Z % 2 = 1`, the signed equation and p ≥ 113. It derives 2 ∣ X from a rank-two determinant-four quotient, the even-Y squared Weil polynomial and the CM negative conjugacy. Construction of the global residual representation and the CM self-twist is still open.
