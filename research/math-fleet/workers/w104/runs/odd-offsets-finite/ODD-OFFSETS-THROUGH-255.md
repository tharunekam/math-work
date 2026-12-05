# Complete classification for all odd offsets through 255

Let q=2^m, m≥6. For every odd h in [1,255], the power x↦x^(q+h) on GF(q²) is a four-uniform permutation exactly in the seven cases below. These are all named Gold, Kasami, inverse Kasami or Bracken–Leander powers up to Frobenius action. The classification is an ordinary theorem with an independently replayable finite certificate.

| m | Ambient degree | h | q+h | Named orbit |
|---:|---:|---:|---:|---|
| 6 | 12 | 9 | 73 | Bracken 3 |
| 7 | 14 | 77 | 205 | inverse Kasami 4 |
| 7 | 14 | 113 | 241 | Kasami 4 |
| 7 | 14 | 129 | 257 | Gold 6 |
| 7 | 14 | 191 | 319 | Kasami 6 |
| 10 | 20 | 33 | 1057 | Bracken 5 |
| 14 | 28 | 129 | 16513 | Bracken 7 |

The uniform geometric argument in [ODD-OFFSETS-THROUGH-63.md](ODD-OFFSETS-THROUGH-63.md) excludes every q≥h⁸ by a six-input fibre. Below the cutoff the registry enumerates 6,019 pairs. There are 2,824 nonunits, 175 with Frobenius restriction, 119 covered by the antipodal-cubic theorem, eleven covered by the exact q+11 theorem, seven named positive cases, and 2,883 original six-input certificates. The checker recomputes all 17,298 full-field derivative values in their stated quadratic towers, checking separateness, the irreducible ground modulus and the trace-one tower parameter.

The 63-offset and 255-offset replays share the same complete table; each run filters to its requested bound. The reconstruction uses 2,827 trace-tag factorizations and 56 direct small-field searches. The ground/trace construction is not assumed by the independent witness replay.

    python3 verify.py 255
    python3 verify.py 255 --build

See verified-255.json for the machine-readable partition, and the smaller classification for the witness row and tower encoding. Named lower and upper bounds use the usual exact classical theorems for the displayed families.
