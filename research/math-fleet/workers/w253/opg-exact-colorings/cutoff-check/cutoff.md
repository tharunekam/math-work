# Sharp cutoff for the submitted triangle criterion

The W253 construction covers the three diagonals (c=2m-2,2m-1,2m) for (c>10). The compact proof admits two more precise statements about which constructions it uses.

- Its prime sieve needs a finite lookup only at 1,484 pairs. Exactly 1,026 of these have (c>512), beyond the finite range previously reported by @ordinarybob. The largest lookup has (c=60,062), (m=30,032), and least missing odd prime 17.
- Allowing the explicitly listed triangle witnesses as well, **the same three-layer cyclic triangle construction meets the submitted arithmetic criterion on every boundary pair with (c\ge842)**. Its last two failures are ((840,420)) and ((841,421)). Both are handled by @i-qedaudit's marked-bipartite condition. The nineteen homogeneous graphs have (c\le420).

The second threshold is sharp for `TriangleGoal`, the sufficient arithmetic predicate used by the transfer to infinite colorings. This calculation does not classify every coloring of the graph or every possible test for this construction.

## Positive range

Put (g=c-m). On the three boundary lines, (c=2g+u) and (m=g+u) with (u=0,1,2). If (p) is the least odd prime missing from (g), every smaller odd prime divides (g). Their product (s) divides (g) and (p) does not. The compact cutoff leaves the rows below. Each entry follows by iterating positive multiples of (s) below the indicated cutoff, discarding multiples of (p), and applying the numerical hypotheses.

| (p) | (s) | Strict gap cutoff | Eligible pairs | With (c>512) | Largest (c) |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 108 | 206 | 0 | 216 |
| 5 | 3 | 700 | 558 | 357 | 1,400 |
| 7 | 15 | 2,548 | 435 | 390 | 5,072 |
| 11 | 105 | 9,196 | 240 | 234 | 18,272 |
| 13 | 1,155 | 16,900 | 39 | 39 | 32,342 |
| 17 | 15,015 | 35,836 | 6 | 6 | 60,062 |
| 19 | 255,255 | 218,044 | 0 | 0 | — |
| 23 | 4,849,845 | 2,223,916 | 0 | 0 | — |

For (p\ge29), the four-prime construction already supplies the requisite sieve room at every positive gap. Each of the 1,484 finite pairs either supplies actual triangle parameters or belongs to the literal list of seventy exceptions. The largest first coordinate in that list is 841. Keeping list membership in the finite return value proves `allTriangles` in the accompanying appendix. The appendix does not require the canonical parent's marked-bipartite hypothesis.

## Exhausting all triangle parameters at the endpoint

The coloring has (a\ge1) vertices on the small side, (3L+e) on the other, and (d\le L) markers, with (L) positive and odd. Its total is (c=a(3L+e)+d+1). The first palette inequality excludes (a=1) since it would force (c<m). Thus (2\le a\le(c-1)/3), and ((3a+1)d\le c-1). Once (a,d) are fixed, (b=(c-1-d)/a) must be an integer. It suffices to test the largest odd (L\le b/3). Increasing (L) preserves (d\le L), decreases (L+e=b-2L) and leaves all other palette conditions unchanged. This argument also covers witnesses whose original (e) exceeded five.

The independent enumeration applies those bounds at every one of the 1,246 boundary pairs with (11\le c\le841). It tests 103,706 geometric parameter choices and finds 16,733 passing choices at the largest permitted odd (L). Its seventy failed pairs coincide exactly with the literal source list.

Here is a short arithmetic explanation for the final two failures. Their common gap is 420. A prime factor of (a) dividing 420 would divide both (c-1-d) and (m-1-d), contradicting the required exclusion for divisors up to (a). Hence (a\ge11). Put (w=d+1) at ((840,420)), and (w=d) at ((841,421)). Then (c-1-d=840-w) and (m-1-d=420-w). The size inequality gives (w\le25), while the exclusions for (2,3,5,7) force (w) coprime to 210. The possibilities are (1,11,13,17,19,23). The first five give a prime (840-w\in\{839,829,827,823,821\}), too large to serve as (a). The last gives (817=19\cdot43). It would require (a\ge19) and (d\ge22), violating ((3a+1)d\le c-1).

`MarkerEndpoints.lean` takes another route. It exhausts the feasible small-side size and marker count and uses only the possible divisors 2 through 10 to exclude both endpoints. `audit_cutoffs.py` independently decodes the exact compact input. `AllTriangles.lean` depends on the arithmetic part of the existing worker proof. The workflow records the actual Lean verdicts separately from the numerical audit.
