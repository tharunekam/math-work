# Two further inverse-restriction slopes excluded in every odd half-degree

Let m≥5 be odd and Q=2^m. Each power exponent 5Q−6 and 6Q−7 has a derivative fiber of at least six inputs at a non-real output in GF(Q²). For those exponents that are units, this excludes both their Frobenius orbits and the orbits of their compositional inverses from the uniformity-four count. On the base subfield both powers act as inversion.

| Exponent | Torus slope up to sign | Residual degree N_a | Certified smooth witness half-degree P | First odd m covered by the curve bound | Independently replayed finite rows |
|---|---|---:|---:|---:|---:|
| 5Q−6 | 11 | 47 | 53 | 89 | 23 |
| 6Q−7 | 13 | 62 | 67 | 95 | 23 |

These are ordinary all-degree theorems obtained from GENERAL-SMOOTH-DESCENT.md and the finite certificates in fixed-witnesses.csv. For a=5 the degree-53 row belongs to the output line b=r+ω and has nonzero pairwise distinct input relative traces. Thus P=53>47 supplies a geometrically integral binary curve of projective degree at most 13^6. Its Hasse–Weil bound gives the conclusion in every odd m≥89. The corresponding row for a=6 uses P=67>62 with degree at most 15^6 and covers odd m≥95. The independent verifier rechecks both closed-point Jacobians and the inequalities. The remaining odd m≥5 each have a witness on their own field or an odd-index subfield, including m=5 using a non-real output off the chosen line. All 46 rows are actual values and may be replayed without running a search or symbolic elimination.

An integer with low p bits equal to A and high p bits equal to T denotes A+Tω, where the base field is binary polynomial arithmetic modulo the CSV modulus and ω²+ω+1=0. Row x0,x1,x2 supplies those three inputs and their XOR-with-one partners. The output is represented the same way. The independent verifier uses carryless multiplication and binary powering, checks each modulus for irreducibility, confirms the three disjoint pairs and their six full-field outputs, and establishes subfield coverage.

```sh
python3 verify-fixed.py
```

The optional search script specializes the trace resultants in resultants.jsonl. Its Field helper is shared with the separate slope-five packet at ../resume-family/slope5.py. The first six symbolic resultants can be regenerated with SymPy. Finite search trials in fixed-witnesses.csv may denote a prescribed-output trial or a direct random input index; the witness validation only uses the explicit inputs, output, field polynomial, parameter a and half-degree.

```sh
python3 eliminate.py 1 2 3 4 5 6 > resultants.jsonl
python3 search-fixed.py 5 53 --trials 100
python3 search-fixed.py 6 67 --trials 100
```

ARBITRARY-NONREAL-OUTPUT.md gives the separate effective surface criterion when a witness lies off this line. The general theorem has a fixed-slope finite-test hypothesis and does not classify all slopes or all power exponents uniformly in field degree.
