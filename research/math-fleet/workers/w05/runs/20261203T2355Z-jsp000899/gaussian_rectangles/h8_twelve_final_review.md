# Final independent review of the twelve-distance Harborth result

**Confirmed scope.** A finite set of distinct real planar points in general position containing Harborth's eight-point seed and realizing at most twelve positive distances has at most 24 sites. Combined with the earlier eleven-distance analysis, this gives the Erdős 1082(i) lower bound for sets containing that seed up through cardinality 27. The upper bound 24 is not asserted to be attained.

`h8_twelve_reduction_review.md` verifies the twelve-value type count, the one-orbit bounds for zero and two old hits, the exclusion of zero/one coexistence, and the reduction of a five-site one-hit orbit to finite algebraic tests. I independently checked the remaining two computations and reran all four programs used across the argument.

## Two old hits mixed with one

`two_one.py` imports the exact eighteen pools derived from 144 old-two-hit locations. Each pool has six different fresh values; an alleged one-old site's seven fresh values would overlap it in at least five. The pool stays unchanged under the seed's D₄ symmetry, so the seed realizing the old length can be normalized to either the outer or inner representative without fixing the location of the two-hit point. A second seed realizes one of the pool's six values. The program includes every other seed as this second center and both signs of the circle intersection, retaining even a boundary case if its interval does not prove negative height.

For an intersecting branch, the ordered pair of centers, their two exact distance indices, and the sign of the nonzero oriented area specify a unique point. The dictionary excludes it only when those data coincide with an already known two-old point. The fresh radius identity in the dictionary uses exact radical arithmetic from `../theory/harborth_old_hits.py`; the sign interval must exclude zero. All 432 dictionary eliminations are therefore legitimate. The other 8,564 branches admit fewer than five possible pinned matches even under an interval overlap count generous enough to allow different fresh lengths to match the same pinned value. These exhaust 8,996 branches and exclude coexistence.

## One orbit supplying five members

In the coordinates of `pure_one.py`, the known old circle gives R=2s·q+c−|s|². Enforcing either 4R or 4y² equal to an old or pinned length then gives Ax+f(y)=0 with f of degree at most two. If A≠0, substitution in the old circle gives (f+Asₓ)²+A²((y−sᵧ)²−c)=0. If A=0 the necessary polynomial is f. In both branches the source directly verifies that the physical polynomial is not the zero polynomial. Multiplication by its field conjugate produces a rational polynomial that includes all physical roots. Square-free real-root isolation on the full real line avoids missing endpoints, multiplicities or orientation charts. With A=0 the two x branches from the old circle are both included, with exact tangency allowing the coincident branch. Interval rejection uses only disjoint enclosures.

Since five members of the orbit realize every within-orbit distance, all the seed distances, all its pinned distances, and all six listed orbit distances must be included for any admissible root. Greedy interval scheduling counts disjoint intervals, which is a valid lower bound on the number of their distinct underlying values. It already gives at least thirteen for 337 of the 443 candidate branches.

I checked `pure_one_certify.py` on each of its two algebraic branches. It identifies the real root by its rational isolating interval and the unique irreducible factor φ containing that root. To decide a real-field polynomial identity a(y)+√3 b(y)=0 it reduces both rational polynomials modulo φ. If neither residue is zero, the norm must vanish modulo φ and the two residue evaluations must have opposite signs in the chosen physical embedding. The code requires strictly sign-definite intervals for both. For A≠0, substituting x=−f/A converts a proposed seed line directly to such a test. For A=0, a horizontal line is tested directly; otherwise the candidate line prescribes x uniquely at the given y. Squaring tests the old circle, followed by a signed x−sₓ test to enforce the selected branch, or an exact test for x=sₓ at tangency. All 106 remaining points have a certified collinear triple with seed sites. The degrees of their rational minimal polynomials in y are one for 37, two for 67 and four for two. No candidate remains.

Thus a one-hit orbit can supply at most four sites. Four possible one-hit types supply at most sixteen in all. Mixtures with either of the other hit counts have been excluded. In the absence of any one-hit site the independent eight-site bounds for the zero- and two-hit cohorts likewise give at most sixteen extras. Adding the seed proves the theorem; there is no residual branch. This does not give an upper bound of 24 once thirteen or more distances are permitted.

## Independent replay

Each command is `python research/harborth_d12/<program>`. The hashes below are SHA-256 of the reviewed source and the independently reproduced complete standard output. All programs exited successfully.

| Program | Source SHA-256 | Reproduced output SHA-256 |
| --- | --- | --- |
| `zero_one.py` | `edd435782d98122b39a785de535ac2e8ef9e87795329c9ec04cbe9adeb1b4a3e` | `4818d344d1666c2c2fd3bebb70b8bf36ef9b7e80f8b6c338c618b7ec4ebbd695` |
| `two_one.py` | `d54dc3f04a62b50f8c995eca14c19abc738e9a0d78ca4b157d7a30d67e0fc5c0` | `da1417fab8c142d3e8c92fe35fd219acb3ee257ed95e2d041c925b23b4572b16` |
| `pure_one.py` | `af914e5f2e92b2787eaf4053a97e9575ac3cfebe52df21d6ae7fdda03d9e33d2` | `b1e9c8c922334a81cd7ff5b7ec072f9323399a8c5e414f6f99b0201979fb5d84` |
| `pure_one_certify.py` | `07f6e1bd22e990b3522bbf47640eadd939f1ffc698d3bae806a38e62ae9a3636` | `093454867f610306fe3c884a9b9e58b7388648cbf22085f46908512af75ad7f6` |
