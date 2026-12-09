# Collinear cutoffs at eight and nine distances

Two unconditional order bounds follow from the ordered line system and the equidistance of two marks about their midpoint.

| Marked collinear sites | Total allowed distances | Maximum possible order certified | First order where the marked line is excluded |
| ---: | ---: | ---: | ---: |
| 6 | 8 | 12 | 13 |
| 7 | 9 | 11 | 12 |

The numbers in the third column are upper bounds. The pencil of line templates, their physical specializations, and the finite reductions supply upper bounds independently of any rarity hypothesis.

### Ordered line classification

The proof of the enumeration is in [seven-line-eight.md](seven-line-eight.md). For six marked sites the numbers of fixed templates with respectively 5, 6, 7, 8 internal distances are 1, 4, 10, 22. At 7 and 8 internal distances the enumeration also returns 7 and 40 ordered projective-line charts. For seven marked sites with respectively 6, 7, 8, 9 internal distances there are 1, 4, 17, 47 fixed templates, and there are 21 additional ordered projective-line charts at 9 distances.

The linear-system basis represents every moving rank as a rational linear combination of two free ranks. Normalize the second free rank to one, let the first be \(t\), and clear rational denominators by a common similarity. Each marked position and each old ordinary length is now an integer affine polynomial in \(t\).

### Fixed lines with a small number of old lengths

A circle cuts the marked line in at most two sites. Two old spokes give the horizontal coordinate and squared height by subtraction. If there is exactly one old spoke and more remaining marked sites than fresh lengths, two fresh spokes are equal. The perpendicular bisector fixes the horizontal coordinate at the midpoint of two marks, and the single old spoke fixes the squared height.

Only the six-term arithmetic progression at distance cap eight permits an outsider with no old spoke. Such an outsider uses all three fresh distances twice and lies on the central perpendicular bisector. For a fixed global palette, the smallest of the three squared radii determines the squared height. This gives at most two such outsiders. When every other outsider has only old spokes to the line, the bound is two plus the five-distance grade. Otherwise, a fresh rational squared spoke of another outsider equals one of the three distances on the central perpendicular bisector. Subtraction enumerates every possible rational squared height in this case. Exact rational profiles and the quadratic residue extension give maximum 12 in the progression case. All other fixed six-line templates have maximum at most 9. At seven marked points and cap nine, the six-distance progression has maximum 11 and the remaining fixed templates have maximum at most 10.

### Moving lines

All moving cases above have fresh budget \(b\le 1\). At most \(2b\) spokes from a single point to the marked line can be fresh. Two of the first \(2+2b\) marks have old spokes. Prescribing those squared lengths \(f,g\) determines \(x=U/D\) and the squared height by the same subtraction formula. The denominator is twice a difference of distinct marked positions. Every squared spoke has a polynomial numerator over the common denominator \(D\). The old squared lengths acquire the same denominator. These numerators have degree at most three.

Outside the zeros of the nonidentical equalities, each admissible pair profile has a fixed horizontal coordinate and squared height over \(\mathbb Q(t)\). Each normalized pair accounts for at most two physical sites, or one when its height vanishes identically. An identically zero squared spoke is excluded because the outsider would equal a marked point in every real realization.

For a profile exceeding the fresh budget, choose \(b+1\) formally distinct fresh spokes. To become compatible, at least one must equal an old spoke or two must coincide. Factor those degree-at-most-three differences exactly. For each irreducible factor retain the profile only if all marked spokes fit the budget modulo that factor, the prescribed old lengths remain nonzero and distinct, and the pair denominator survives. This gives all exceptional real parameters. Repeated chart representations and conjugate roots may overcount.

For each exceptional field the finite-field verifier uses a prime with a simple root of the defining polynomial and pairwise distinct nonzero old squared lengths. Two physical observers mapping to the same horizontal coordinate and squared height share at least \(n-4b\ge 2\) actual old spokes. On those two marks the distinct old labels identify identical exact radii, so the observers already have the same exact coordinate and squared height. Both signs of the height are included. When the height reduces to zero, the verifier permits two slots if any corresponding pair descriptor has nonzero height in the exact field. A reduction to a marked point forces a real observer to coincide with that mark by the same two-spoke argument. All simultaneous square roots exist in the residue quadratic extension. The finite search permits every configuration that can lift to a physical board.

At six marked sites, all 47 moving charts have maximum at most 9. Their supports include 497 chart–factor pairs for the seven-distance charts and 256 for the eight-distance charts. At seven marked sites, the 21 moving nine-distance charts have maximum at most 10 across 162 chart–factor pairs.

### Reproduction

The ordered line solver is `seven-line-patterns.cjs`. The fixed rational observers are in `seven-line-observers.cjs` and the fixed outputs are `fixed-line-6-8.json` and `fixed-line-7-9.json`. For an ordered chart run `node moving-line-grade.cjs N Q CAP I` with the number of marks, internal distance count, ambient distance cap and zero-based chart index. The corresponding outputs are the `moving-line-6-7`, `moving-line-6-8` and `moving-line-7-9` JSON blocks. These are executable algebra and enumeration certificates. The root Lean theorem remains open.
