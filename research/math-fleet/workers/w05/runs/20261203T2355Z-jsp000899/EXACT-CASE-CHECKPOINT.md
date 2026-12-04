# Exact case checkpoint: two completed restricted theorems

The original target is still open in this run: **JSP-000899, `Erdos1082.erdos_1082.parts.i`**, the global distinct-distance problem for a finite planar set with no three collinear. No full-target Lean proof, official checker acceptance, prize submission, upstream PR, merge, or prize award is recorded. The results below are restricted mathematical theorems with exact computational certificates and independent replay. Their priority in the literature has not been established.

## Twenty-four and twenty-five points in the Eisenstein field

Every set of 24 or 25 points in `Q(sqrt(-3))`, embedded in the real plane, with no three collinear determines at least twelve distinct positive distances. Combined with the earlier checkpoints, the required half bound is now established in this field through 25 points. This includes arbitrary coordinates in the field and arbitrary scale; it is not only a bounded lattice search.

The new ingredient is an eight-point incidence theorem: an eight-point set in this field with at most five distances has at least 25 isosceles incidences, where one incidence is an apex and an unordered pair of other points equidistant from it. A putative 24-point exception would require an eight-point residue class with at most 24 such incidences.

The exact finite certificate starts with all necessary five-point color patterns and generates 449,994 rooted, labeled eight-point patterns. Relabeling points and distances gives 6,806 representatives. Planar Gram-matrix minors exclude 6,646 by exact rank saturation and 159 by rational row-space certificates. The final pattern forces `(d-1)^2*(16*d^2-12*d+1)=0` for a rational positive distance ratio `d != 1`, which is impossible. Both the author and an independent reviewer rebuilt all enumeration and elimination stages and compared output hashes.

- Proof: `theory/eisenstein-twenty-four.md`.
- Complete replay: `python research/theory/replay_eisenstein24.py --all` from a replay root arranged as described in `REPLAY.md`.
- Replay receipt and dependency hashes: `theory/eisenstein24_replay.txt` and `theory/eisenstein24_manifest.json`.
- Independent mathematical audit and replay hashes: `gaussian_rectangles/k24_25_independent_review.md` and `gaussian_rectangles/k24_25_independent_receipts.json`.

The finite verification and geometric reductions have not been formalized in Lean. The convex nonagon classification used in one branch is Erdős–Fishburn, *Convex nonagons with five intervertex distances*, DOI `10.1007/BF00147368`; the manuscript identifies where it is used.

## A sharp bound when a regular pentagon is present

A finite set in the real plane containing a regular pentagon, with no three collinear and at most seven distinct positive distances, has at most fifteen points. A regular 15-gon attains the bound. This result permits arbitrary real coordinates for every additional point, including points on the seed's symmetry axes.

The pentagon has only five symmetry axes, each already containing a seed vertex. In a hypothetical 16-point set, at least six new points must therefore lie off the axes. Their five distances to the seed are distinct. Exact moment identities reduce their possible spectra to a small number of dihedral orbits. The final remaining case gives 98 nonidentity circle equations and 255 algebraic anchor descriptions. Independent replay excludes 124 by distance counts, 101 by exact forbidden collinearities, and the remaining 30 by checking every possible second-orbit match and the distances forced by six points in one orbit. All 404 possible signed second-orbit intersections fail the required matching condition. The last 30 full-orbit lower bounds are at least ten, eleven, or twelve distances, all exceeding seven.

- Proof and source manifest: `pentagon_d7/proof.md` and `pentagon_d7/receipts.json`.
- Six replay programs and their frozen JSON results are in `pentagon_d7/`.
- Independent analytic review: `gaussian_rectangles/h5_seven_reduction_review.md`.
- Independent final audit and exact replay hashes: `gaussian_rectangles/h5_seven_final_review.md`.

Interval computations use outward enclosures only to certify separation or strict signs. Exact polynomial identities, root isolation, and physical-embedding sign checks handle equalities. Overlapping intervals do not certify equality. No unresolved algebraic description remains in this restricted theorem.

## Lean status and continuation

The two polynomial helper lemmas from the preceding checkpoint remain checked with exit code zero and the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. They are `lean/HarborthMoments.lean` and `lean/PentagonMoments.lean`, with their separate checker logs and receipts. These are only moment implications; they do not formalize either complete restricted geometric theorem or the original prize target.

The next disjoint research tasks are: extend the Eisenstein-field incidence argument to 26 points, investigate unrestricted configurations containing a square, and analyze configurations with a large cocircular subset. All remain research until their precise claims are independently reviewed. Continue to obey the live fleet lease and current submission rules. A future publisher must require a complete original-target solution and an authentic original-target checker receipt before making a prize submission.
