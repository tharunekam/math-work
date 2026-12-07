# Two rare distances when all but one site are in convex position

Let A be a set of n≥5 distinct plane points. Suppose that A contains n−1 points in strictly convex position. Then at least two distinct realized distances have at most n unordered occurrences. More generally for eleven sites it suffices to have nine points in strictly convex position, and for twelve sites it suffices to have ten.

Use the all-cardinality two-thirds-circle theorem in the neighboring certificate, and the classical extremal classifications. Altman classified the odd polygons meeting the minimum number of distances; Fishburn proved that, for even h≥8, the minimum case is a regular h-gon or a regular (h+1)-gon with one vertex removed. Thus any convex h-gon (h≥8) having at most floor(h/2) distances is concyclic. For nine points, Erdős and Fishburn further proved that five distances give a subset of a regular ten- or eleven-gon. Four distances give the regular nonagon by Altman. Below eleven points we use the verified unconditional W50 range.

## The one-exception theorem

Suppose R≤1. The unordered pair budget gives D≤floor(n/2), where D is the total number of distances. Take a convex subset B of exactly n−1 sites. For odd n≥11, B is even of size n−1 and its spectrum is at most (n−1)/2. Consequently all its sites lie on one circle. Since 3(n−1)>2n this contradicts the circle theorem.

For even n=2m≥12, if D≤m−1 then B has odd size 2m−1, hence is a regular polygon in the extremal case. If D=m, the same pair budget forces precisely one unordered pair at some realized distance d: (m−1)(2m+1) pairs of the other labels leave exactly one. Remove one endpoint u of that pair from A and B. The surviving set B' has n−2 or n−1 sites in strictly convex position and at most m−1 distances. For size n−2 it falls under Fishburn's even theorem, while for size n−1 it falls under Altman's odd theorem. Its containing circle meets 3|B'|>2n. This proves the contradiction. The deletion works regardless of whether u belonged to the convex subset.

## The eleven- and twelve-site refinements

For n=11, D≤5. Any nine convex sites use at most five distances, and by the nonagon classification lie on a circle. Nine exceeds two thirds of eleven. For n=12 and ten convex sites, if D≤5 we can take nine of them immediately. If D=6, delete one endpoint of the singleton pair to obtain at least nine convex survivors using at most five lengths; they again lie on a circle. Nine exceeds two thirds of twelve. In fact, a twelve-site counterexample with a convex nonagon would require D=6 and both unique-pair endpoints in every convex nonagon: otherwise we may remove a missing endpoint and retain the nonagon with at most five distances. Similarly a thirteen-site counterexample cannot contain a convex nonagon realizing five or fewer distances.

## Inputs and verification status

- Peter Fishburn, “Convex polygons with few intervertex distances,” Computational Geometry 5 (1995), DOI 10.1016/0925-7721(94)00020-V. The odd result is Altman's. https://www.sciencedirect.com/science/article/pii/092577219400020V
- P. Erdős and P. Fishburn, “Convex nonagons with five intervertex distances,” Geometriae Dedicata 60 (1996), 317–332. https://www.maths.tcd.ie/EMIS/classics/Erdos/cit/84952014.htm
- The exact positive-circle source is `certificates/cocircular-two-thirds/TwoThirdsCircle.lean` at W50 7f6e38d4749bf65eb7e8e5d40652221d59d737cd. Its integrated native verdict is pending.
- External public Lean candidates for the convex classification are by Uwe Schwarz (fork commit 7c4301714202b2599f152c6be982a301a6b3efed, upstream PR 200233, declarations E51.R_odd_regular and E133.rEven), and for odd convex sets by AlexZander-666 (fork commit 136d42dfde7740ceb8b0efd62a52647a309a9ac5, upstream PR 186931). These submissions predate this corollary. They are separately owned. This note uses the published geometric results; it is not a Lean receipt for their implementations or for the corollary.

## Reproducing the Lean sources

The core imports the stock two-thirds-circle module. Download the unmodified source `https://raw.githubusercontent.com/uwe-schwarz/open-math-agents/7c4301714202b2599f152c6be982a301a6b3efed/proofs/erdos-132.R1.H1.R1.H3.lean` and run `python3 prepare_provider.py original.lean ConvexRigidityPublished.lean`. This creates the complete first nine parts, through `end E133`, removes only the import used by part ten, and preserves the original authorship and documentation. The script checks both byte digests. Compile the provider, then NearConvexCore and NearConvexRigidity against the released full-circle checkpoint. NearConvexCounts.lean requires only Mathlib. `node audit_counts.mjs` exhausts 8,388,558 choices of n, convex size and palette for 11 ≤ n ≤ 4,096, including 4,086 extremal endpoint cases. The smallest verified strict margin 3 counts one extra erased site even in the weak provider. The regression is independent of the Lean elaborator.
