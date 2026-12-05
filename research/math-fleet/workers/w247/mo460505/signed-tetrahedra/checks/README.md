# Signed tetrahedra and the six positive section gluings

In the two 133-block packings, at least 42 and 41 rooted physical plane assignments must change, respectively, in a balanced completion with thirteen points per plane. Even allowing independent endpoint swaps on all six directions of every local chart cannot repair either construction while the local charts up to such flips stay fixed. The first obstruction uses seven rooted charts and three parity equations. The second uses twelve charts and six equations. The endpoint-swap obstruction also applies to the 119-, 129-, 130- and 131-block gluings.

| Rooted planes | Triples whose current partial closure reaches 14 | Triples whose closure is exactly 13 | Certified lower bound on changed signed assignments | Equations in endpoint-swap contradiction |
|---|---:|---:|---:|---:|
| 119, eight external planes | 337088 | 33020 | 34 | 3 |
| 129 | 341062 | 34060 | 39 | 6 |
| 130 | 342030 | 34320 | 40 | 4 |
| 131 | 342336 | 34580 | 41 | 3 |
| 133, catalogue repair 2 | 342474 | 35100 | 42 | 3 |
| 133, catalogue repair 3 | 342516 | 35100 | 41 | 6 |

A triple reaching fourteen points under existing lines cannot lie in a closed thirteen-point plane. These results apply to the indicated partial assignments with the 66 vertical lines through the root fixed. The unrestricted existence question remains open.

## The geometric implication

Four rooted direction blocks A, B, C, D meet pairwise in six distinct directions. Choose one signed endpoint on each of the six directions. If the three triples in B, C and D are lines, the triple in A must also be a line. Write x, y, z for the endpoints on BC, BD, CD and a, b, c for those on AB, AC, AD. Any plane Q containing a, b and x contains y from ax, z from bx, and c from yz. If a, b, c are noncollinear, uniqueness of the plane through them gives Q=A, whereas x is outside A. The stock theorem in Tetrahedron.lean proves the implication directly from line closure and the plane axioms.

For each fixed gluing the checker finds signed tetrahedra where the fourth triple fails. It unfolds witnesses into sequences of existing physical lines that start from three points and produce fourteen or more. Each package of k disjoint pairs of rooted blocks supplies a witness on the union of each two pairs. At most one pair can remain entirely intact, so at least k−1 plane assignments must change. The packages have disjoint supports. The files ending in packages.json and verify.py replay the bounds directly on the physical tables.

## Independent endpoint choices

Each incidence of a block and one of its six directions has its own free Boolean endpoint swap. At B, C, D the two local lines on the selected three directions may realize opposite choices on their two internal directions. Given one internal endpoint, the other has a prescribed parity and the outer endpoint is determined. When the three internal constraints are consistent, they have two solutions related by complementing all three internal endpoints. Their two triples at A have an invariant XOR difference. If A contains no pair of triples with that difference, the cycle has to be inconsistent. This yields a necessary parity equation on the six incidence flips on the three internal directions.

The independent verifier checks each necessary equation by enumerating all 64 relative endpoint flips on the tetrahedron. For each rejected parity it exhibits an assignment of the six signed endpoints where B, C, D are lines and A fails. Simultaneously reversing the reference sign at both ends of an edge relabels its global endpoint, so six relative bits suffice. The necessary parity equations sum to 0=1. Parity.lean proves Boolean linearity, and the six Flip modules refute the explicit equation systems for arbitrary assignments. Each such kernel theorem uses only propositional extensionality. The source-table derivation of its equations is checked independently by verify.py. The geometric implication uses the three standard axioms.

## Reproduction

Run from checks. Each sibling model directory contains the numeric tables used by the ambient stock verifications. Direction d in 1..66 has endpoint labels 2d−1 and 2d. The root is zero. Block indices, incidence positions and variable indices are zero-based. Variable 6p+i is the i-th listed direction of rooted block p.

Run `python verify.py 133a 133b 119 129 130 131` and compare the output with verified.json. For the full closure census, compile `cc -O2 -std=c11 census.c -o check` and run `./check ../model133a/model`, selecting each model in turn. The constructive searches are tetrahedra.py, gadgets.py and flips.py. Run `bash verify-lean.sh` using the official Lean 4.33.1 binary. The release digest, module hashes and axiom reports appear in kernel-receipt.json.
