# Certified rank obstructions for every squarefree twist parameter through 4096

For each of the eleven primitive branch shapes associated with the catalogued five-input examples, take every positive squarefree d≤4096. The 2491 parameters give **27401 rational elliptic curve classes**. Full two-descent proves rank zero for **4076** of them. Each of these 4076 entire rational isogeny classes has no positively marked primitive triple. A further 9343 curves have Mordell–Weil rank at most one.

| Full two-Selmer dimension minus two | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Curves | 4076 | 9343 | 8151 | 3998 | 1395 | 339 | 90 | 9 |

For d=806,871,986,2405 the rank-zero obstruction applies to seven of the eleven shapes simultaneously, the highest simultaneous count proved by this calculation. A positive two-Selmer bound alone does not determine whether any positive input exists.

On roots 0,dp,dq, the Kummer representatives are supported on −1 and the primes of 2dpq(q−p). The real local condition requires the first square class to be positive. At each odd bad prime the verifier finds the full local image of size four, and at two the image of size eight. An abscissa whose three branch differences have square product in the local field gives a local point. Nonzero branch points are handled by the derivative formula, and the growing local image must reach its exact theoretical cardinality. The code takes the binary orthogonal complement of each image, intersects all pulled-back conditions by arbitrary-width binary elimination, and subtracts the two dimensions of rational two-torsion. At all remaining primes the usual unramified condition is satisfied by these supported classes. [Earlier full two-descent verifier](../five-mark-1-2-53/split-descent.mjs)

For a fixed primitive shape and prime, twists whose ratio is a local square have the same Kummer image. Their isomorphism rescales every abscissa difference by that local square. Thus the full enumeration can reuse local-image computations by local square class. The independent uncached verifier also checks the first fifty twist parameters and spaced samples wherever its bit width applies. The ledger encodes one bound per positive squarefree parameter in increasing order. The named shape and the per-bound counts accompany each row.

In these eleven twist families rational torsion consists exactly of the four branch points, and only one curve in each rational isogeny class has full rational two-torsion. A rank-zero result therefore excludes all positive integral charts on the entire class. [Uniform torsion and isogeny argument](../nine-marked-quadratic-twists/TwistSigns.md)

Run `node verify.mjs` to reproduce and cross-check the complete 27401-class table.
