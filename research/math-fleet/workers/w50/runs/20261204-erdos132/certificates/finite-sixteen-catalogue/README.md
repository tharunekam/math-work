# Erdős 132 for eleven through sixteen points by the published small-distance catalogues

Fix an n-point set A. A realized distance is rare when its number of unordered edges lies between 1 and n inclusive. This is a conventional mathematical proof of the finite range 11 ≤ n ≤ 16. It uses independent published classifications by Wei, Erdős and Fishburn, Shinohara, and the December 6 version of Alon Amit and Claude's computational classification, notably Theorems 1, 16, and 28 of hexagon:2610.00534v3. Catalogue completeness is an external mathematical input. The attached Lean sources express the lattice arithmetic and a real-algebra obstruction with no placeholders. We have not kernel-checked the classifications or this range, and these files do not replace the live eleven-site stock grade.

## A one-site extension test

Suppose at most one distance is rare and let D be the number of realized distances. The diameter is rare by Hopf and Pannwitz. Counting the D−1 other colours at least n+1 times and the diameter at least once gives 1+(D−1)(n+1) ≤ n(n−1)/2, hence D ≤ floor(n/2). When n=2m and D=m there is equality. The diameter occurs exactly once and all other colours occur exactly n+1 times. By removing one endpoint of the diameter we get B of size n−1 with at most m−1 distances. If any distance already occurs more than n+1 times in B, the extension is impossible. This criterion only uses the classification of the odd core, plus a separate check of n-point sets using fewer than m distances.

When B is a regular odd polygon on N=n−1 ≥7 vertices, a saturated extension is impossible as well. Normalize its circumradius to one, let x be the new site, and let b be its distance from the center. Each of the (N−1)/2 old chord lengths already occurs N times, so it needs exactly two new spokes. The remaining spoke must be the singleton diameter. If b=0, all N spokes agree, contrary to the required profile. For b>0, a pair of equal spokes forces x to lie on a perpendicular bisector of two vertices; such a bisector is a symmetry axis of this regular odd polygon. The involution along that axis fixes one vertex and pairs all other vertices. The fixed vertex gives the singleton farthest spoke and is opposite the direction of x. With θ=π/N, the squared lengths of the paired spokes are

    1 + b² + 2b cos(2jθ),    1 ≤ j ≤ (N−1)/2.

They strictly decrease with j. The old chord squares 2−2cos(2jθ) increase with j, so equality of the two sets pairs them in reverse order. The largest non-singleton spoke therefore has

    1 + b² + 2b cos(2θ) = 2 + 2cos θ.

Because 0 < cos(2θ) < cos θ, this forces b>1. Subtract the next largest equality. The difference of two cosines gives 4b sin(3θ) sin θ on the spoke side and 4 sin(2θ) sin θ on the chord side. Hence b sin(3θ)=sin(2θ). But 0<2θ<3θ<π/2 for N≥7, so b<1. This contradiction is independent of the all-n circle proof and of any high-dimensional computation.

## Checking the catalogue

For triangular lattice coordinates the squared distance of displacement (a,b) is a²+ab+b². Similarities preserve all unordered multiplicities. The supplied exact enumerator counts each unordered pair once. The catalogue uses the lattice set H of 13 points at squared radius 0, 1 or 3, the two extensions E1 and E2 on 16 points, and the 15-site set F. Their coordinates in lattice-shapes.json come from equations (1) and Section 8 of the paper. The eleven-site witnesses are direct subsets of E1. Three different sorted multiplicity lists prove they are pairwise nonsimilar, and each differs from the regular 11-gon. Wei's four-class theorem therefore proves they exhaust the eleven-site case.

| n | Reduction and frequency computation |
| --- | --- |
| 11 | By Theorem 28, at most five distances gives the regular 11-gon or one of three lattice sets. The latter histograms are (2,9,10,13,21), (3,10,10,12,20), (3,10,12,12,18). Each has at least two rare distances. In the regular case all five occur eleven times. |
| 12 | At most five distances gives the unique lattice set with histogram (3,12,12,15,24). For D=6, delete a singleton endpoint. The three eleven-site lattice cores have maximum frequency at least 18>13. The remaining core is a regular 11-gon, ruled out by the one-site test. |
| 13 | Theorem 28 gives the regular 13-gon, the regular 12-gon with center, or H. For the 12-gon with center the radius coincides with the two-step chord, giving multiplicity 24, and e.g. the diameter and side have multiplicities 6 and 12. H has histogram (3,6,12,15,18,24). |
| 14 | No fourteen sites determine six or fewer distances. If D=7, delete a singleton endpoint. H and the regular 12-gon with center each already contain 24 edges of one length (>15). The remaining option is a regular 13-gon. |
| 15 | Theorem 16 gives the regular 15-gon, F, or any single-vertex deletion from E1 or E2. Across all 33 marked lattice representatives including repeated similarity classes, the least number of rare distances is 3 and the largest multiplicity ranges from 27 to 31. |
| 16 | For D≤7, Theorem 1 gives E1 or E2, with histograms (4,6,9,20,24,24,33) and (6,6,9,18,24,24,33). For D=8 a singleton deletion yields a fifteen-site set of Theorem 16. All lattice cases have a frequency at least 27>17, and the regular 15-gon cannot have a saturated extension. |

With the previously checked W50 cases 5 through 10, any counterexample to the finite question has at least 17 sites in the ordinary mathematical argument. The verified unrestricted Lean cutoff remains 10. Formal use of this route requires kernels for the cited catalogue completeness theorems and the geometric classification-to-coordinate maps. The separate independent W50 eleven-site proof search remains relevant because it does not assume Wei's classification.

## Executable files and primary sources

Run `node check.mjs` in this directory to reproduce `counts.json`; the program uses only exact integers. `AmitWeiCounts.lean` is an independently expressed stock-Lean decidable certificate of the named lattice facts. `OddPolygonExtension.lean` proves the real-algebra contradiction after deriving the two top-chord equations. Neither file asserts a catalogue axiom.

- Amit and Claude, *The Largest Planar Seven-Distance Sets*, version 3, PDF dated December 6, 2026. https://hexagonmath.org/pdf/2610.00534v3
- X. Wei, *Classification of Eleven-Point Five-Distance Sets in the Plane*, Ars Combinatoria 102 (2011). https://combinatorialpress.com/ars-articles/volume-102-ars-articles/classification-of-eleven-point-five-distance-sets-in-the-plane/
- M. Shinohara, *Uniqueness of maximum planar five-distance sets*. https://www.sciencedirect.com/science/article/pii/S0012365X07006498
- Erdős Problem 132 record and references. https://www.erdosproblems.com/132
