# A finite lower bound for all interval lengths from 20 through 39,595

For every integer m with 6≤m≤199, there is an integer Sidon set of m marks in [1,(m−1)²−5]. Thus, for every integer N with 20≤N≤39,595,

$$
 h(N)\;\ge\;\left\lfloor\sqrt{N+5}\right\rfloor+1.
$$

Take m=⌊√(N+5)⌋+1. The range on N gives 6≤m≤199 and (m−1)²−5≤N. Apply the certified m-mark witness and interval monotonicity. This statement covers all 39,576 interval lengths in the stated range.

The base file fifth-moment-results.json gives 56 integer rulers, one for each prime-power order q in [7,199]. For each m≤q, the verifier takes consecutive marks of the q-ruler on the circle of circumference q²−1, shifts the first mark to 1 and measures the surviving interval. The undilated rulers suffice except at m=20,21,140,141. For those four sizes, multiply all base residues by the following unit modulo q²−1 before selecting the crop.

| m | q | Multiplier | Zero-based start | Interval width |
|---:|---:|---:|---:|---:|
| 20 | 23 | 7 | 11 | 330 |
| 21 | 23 | 5 | 17 | 395 |
| 140 | 149 | 19 | 63 | 19,099 |
| 141 | 149 | 41 | 63 | 19,315 |

The six-mark witness is {1,2,5,11,13,18}. The remaining witnesses and their extraction indices are recorded in all-integer-fifth-results.json. Each witness is certified directly on the integers by its positive differences, so the finite theorem does not depend on proving that the source sets are modular Sidon or that a field search found them.

Run `python verify-all-integer-fifth.py` alongside fifth-moment-results.json (SHA256 55470f82debc57b42feef194ae5e9dc51a6df5c107af99c7c17889c6ecd34b35). The exact replay verified 194 mark counts and 1,313,380 positive differences, exiting zero with empty stderr. The 21,854 output bytes had SHA256 c86b93f0ccf9fbfcb46c90d093743b042ab555422b9e41f3a2b5ebb02b0ca1a0. The bound here is an ordinary finite theorem. The eventual all-N lower estimate in the Erdős 30 prize remains open.
