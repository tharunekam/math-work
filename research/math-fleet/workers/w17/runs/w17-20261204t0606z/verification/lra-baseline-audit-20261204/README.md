# Independent audit of the strengthened Vega LRA baseline

## Result and exact scope

Every finite and rational sufficiency check in this audit passed. The canonical graph agrees with the solver's sixteen neighbor masks. All 62,014 capacity profiles, all 103 collar records, all 412 nontrivial Mantel guards, all 1,840 orientation-deduplicated motifs, the five standard threshold profiles, and the 238 archived threshold cuts satisfy their stated mathematical conditions. The rational polygon has exactly the expected 34 vertices and lies strictly inside the required disk.

The full LRA problem is still open. The owner’s independently retrieved raw result reports **unknown, timeout** for the unrestricted query and both queries with additional independent-mass caps. No infeasibility or full theorem acceptance is recorded. The current canonical worker still has its one remaining proof obligation.

This audit used Python integer and rational arithmetic plus a direct review of the existing Lean interfaces. It is not a Lean kernel check. The existing kernel acceptance for the C5 helper and its 103 concrete records is recorded separately.

### Frozen inputs

The [input directory](inputs) preserves each source by its original Git blob:

| Input | Git blob |
| --- | --- |
| Current worker, including RemainingCertifiedInterior | 8538b299ed97472a11e89cac1621d96ae5e8757c |
| Strengthened solver generator | 06557f932da7e02a56c8ff318fb18813ee6f09ed |
| Compressed capacity bank | b319d89e3baeab95c2da19511fa62515c154dc83 |
| C5 support and coloring catalog | 00a970659d1aeab3d454754a62e6eb0f9d8c31bd |
| Clipped-pair scalar helper draft | 953af57f1b00698af9e440a8bfa7f7ba32fb4367 |
| Raw strengthened-query result | ed69da9f33c26cbed65f5f1c99ae8508c8cec980 |

The worker is from commit 824e5a8c8e124e4d2a7afed68fd39c45db6c62dc. Its exact target is Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1. The [machine receipt](receipt.json) records input SHA-256 values, all counts, the solver's query hashes, and proof-status boundaries.

## How the LRA domain relates to the actual Lean goal

RemainingCertifiedInterior assumes nonnegative weights of total one, the four specified positive pairs, the core and parity-side bounds, density above 4/25, strict independent-mass bounds below 2/5, all paired-cut obstructions, a vertex of weighted degree above 13601/40000, all individual weights below 1/5, and the stated C5, FiveCap, anticomplete-fill, Mantel-fill, cheap-shore, deleted-collar and two explicit-mask exclusions.

The solver retains a selection of the linear consequences. It omits nonlinear density and paired-cut requirements and uses only selected rectangular consequences of the anticomplete product condition. It does not explicitly encode FiveCapRegion or the complete cheap-shore condition. The two old HasExactMaskRegion disjuncts are not explicitly encoded under those names; some may be subsumed by new motif guards, but this audit does not assert such subsumption.

These omissions enlarge the search region and preserve the usefulness of an eventual unrestricted UNSAT result. A SAT point in this relaxation is not automatically a point satisfying every actual Lean hypothesis.

The new capacity and motif exclusions require a precise additional logical step. They are valid sufficient conditions for the desired sparse half. Consequently, they may be negated after assuming that the conclusion has no witness, or used in case splits that return a witness whenever a sufficient region is hit. They do not follow merely from the hypotheses already listed in RemainingCertifiedInterior. A Lean proof must implement this witness-producing reduction before using an LRA cover.

The two additional alpha queries impose independent-mass bounds at 7/20 and 9/25. They concern proper restricted subdomains. Even an UNSAT result for one of them would not establish the unrestricted goal without a separate argument for its complement.

## Capacity bank: 62,014 valid sufficient regions

For every profile, the audit independently checked that its vertex groups are nonempty, pairwise disjoint, and contained in the sixteen-vertex universe. Every integer allocation is positive and the allocations sum to 500 at scale 1000. Profiles have between 3 and 13 groups. All 62,014 profiles are distinct.

For groups S,T with allocations h_S,h_T, the upper bound counts the product h_S h_T whenever there is any graph edge from S to T, including the same-group case. Its maximum ordered numerator is 40,000 over denominator 1,000,000, exactly 1/25. All checks use integers.

The mathematical construction is explicit. If mass(S) is at least h_S/1000 for every group, assign a vertex v in S the fractional mass

x_v = (h_S/1000) w_v / mass(S).

All denominators are positive because the allocated mass is positive. Unused vertices receive zero. The result lies between zero and w, has total mass 1/2, and has ordered edge energy at most the profile's quotient bound. The existing half_to_mask theorem then gives an ordinary mask/pivot witness.

The finite calculations establish sufficiency of this bank. The reviewed worker does not contain a generic Lean theorem for this arbitrary disjoint-group construction or a Lean certificate for all 62,014 numerical records. Both are required before using the bank in a final kernel proof. Only profiles actually used by a future certified cover need to be instantiated; no enumeration-completeness theorem is required for a sufficient-region bank.

## Deleted C5 collars: exact correspondence with the checked records

The catalog contains 103 good supports. For each one, the audit checked its five nonempty classes, exact disjoint union, all sixteen labels, and every actual graph edge incident to a good vertex. Every such edge maps to a C5 edge. The complete induced C5-blowup property on each good support was also checked.

The audit parsed all 103 literal good sets and label vectors from the current Lean worker and matched them exactly to the JSON records and the solver's SUPPORTS list. Thus the solver inequality mass(complement S) > 1/50 is the correct strict negation of the corresponding closed collar region.

The generic deletion theorem, collar records and rounding interface were kernel accepted in run 47408586966, evidence commit 4bbbfc46ec05886b402a159ddb2060b3679b59c2. The current worker includes HasDeletedC5Collar and no_collar_mass_gt. The remaining LRA-facing work is a finite sum/mask translation using these exact records; no external classification of all equality cases is needed.

The separate literal five-cycle loop contains 158 induced five-cycle vertex sets. Its incidence and literal-neighborhood exclusions are mathematically consistent with the general C5 hypotheses. A formal translation of these particular bitmask clauses still needs explicit labelled cycles or equivalent closed finite facts.

## Mantel guards: 412, from 442 independent sets

There are 442 nonempty independent sets. Exactly 30 are maximal and have empty anticomplete remainder. The generator skips those, leaving **412** nontrivial guards, not 442.

For each remaining independent S, define T as the complement of S union its neighborhood. The audit checked disjointness and absence of S–T edges. The excluded conjunction is

mass(S) >= 11/50 and mass(S)+mass(T) >= 1/2.

The missing upper hypothesis mass(S) <= 1/2 follows from the actual strict independent-mass bound below 2/5. This conjunction therefore gives HasMantelFill directly. The existing weighted Mantel theorem produces energy at most 49/1250, which is below 1/25.

The exact LRA disjunction is the strict negation of the two displayed weak inequalities. Its boundary handling is correct. A generic bridge from the existing predicate, or closed finite witnesses for these 412 pairs, is still needed to turn the generated clauses into Lean hypotheses.

## Motif family and the inequality correction

The enumerator produces 3,680 oriented records and 1,840 after interchanging A and B is identified. For every record [I,j,A,B,C,D], the audit checked:

- The four nonempty groups are disjoint and have union I.
- The pivot j is outside I.
- A and B are independent.
- C and D have no edges to any vertex of I.
- The pivot's neighbors within I are exactly C.
- Every internal edge of I crosses A to B.

With a,b,c,d denoting the four masses and r = 1/2-(a+b+c+d), feasible mask/pivot inequalities give r >= 0 and r <= w_j. The correct general bound is

Q(choose w I j) <= 2ab + 2cr.

**196 records do not have all possible A–B edges.** Therefore equality with the product expression is not valid for the complete catalog. One example is [504,14,24,192,256,32]. The upper bound remains valid because all masses are nonnegative and missing cross edges only lower the energy.

The proof owner has drafted a generic FourAggregatePattern inequality bridge at blob 1bad21ec9fb81bb76744fa673384bc30db335cf5 and sent it for kernel checking. It uses internal-edge and pivot-edge containment, which are sufficient. The full 1,840-record Lean instantiation remains necessary.

### Threshold and clipped-pair regions

All five standard profiles are symmetric in their first two thresholds and satisfy the exact hypotheses and numerical conclusion of two_component_cost_le. The minimum selector min(a,b) <= c is therefore handled by an A/B swap. All 238 archived cuts were independently checked against their own oriented motif, threshold inequalities and exact rational cost bound. The embedded archive's compressed Git blob is exactly c27a02c4d2f1f2dc023cbf9d1f5ceb3ce7c3df4b.

The clipped guard requires c,d >= 1/10 and, for each t in {c,d},

a+2t >= 3/10, b+2t >= 3/10, and a+b+2t >= 2/5.

Set x=min(a,1/10), y=min(b,1/10). These linear inequalities imply c,d >= 1/5-(x+y)/2. The scalar helper proves the cost bound using those clipped thresholds and the existing monotonicity identity. The source matches the encoded conditions. Its oriented a <= c version must be paired with the symmetric case when b <= c; the proof owner supplied that wrapper at blob 696b594ed1eae1bb5e340203c14646fac04716c6.

This audit establishes mathematical correspondence. Kernel checking of the new scalar helper/wrapper and finite graph catalog integration are separate gates.

## Rational disk polygon

The generator uses radius 7071/25000 and 33 rational points on its first-quadrant arc, with 32 intervening chord inequalities. I independently enumerated every feasible intersection of all facet lines and both coordinate axes. The feasible vertex set is exactly the origin plus those 33 arc points. The positive-coordinate region is bounded; all its vertices have squared norm at most

49999041/625000000 < 2/25.

Convexity of squared Euclidean norm gives the same bound throughout this polygon. This finite rational geometry supports a Lean polygon-containment proof; the Python intersection computation itself is not that proof.

For a feasible motif, the variables encoded in the facets are

u = mass(A union B) = a+b,
v = 1/2-mass(A union B union D) = c+r.

Both are nonnegative. The doubled integer facet expression in the SMT source is exactly twice the rational inequality A*u+B*v <= C. AM–GM gives

2ab+2cr <= (u^2+v^2)/2
         <= 49999041/1250000000
         < 1/25,

with exact margin 959/1250000000. All 1,840 polygon regions use this valid translation. The remaining formal work is the polygon containment lemma, its exact finite arithmetic, the scalar AM–GM helper, and the generic motif bridge.

## Solver outcomes and completion boundary

The archived raw result has SHA-256 70701034ce8e43d00fe2a064bce9c4e0f9124cc67a5d28cd7f46909863d1f2c9. Its three query results are:

| Extra alpha cap | Result | Reason |
| --- | --- | --- |
| None | unknown | timeout |
| 7/20 | unknown | timeout |
| 9/25 | unknown | timeout |

The exact query hashes and elapsed times are in receipt.json and the raw result. There is no global UNSAT certificate. An eventual UNSAT outcome would still require a Lean-checkable arithmetic/case certificate and all the witness-producing bridges described above.

## Reproduction

The archived audit.py is the exact executed in-memory Python audit. It receives a JSON object containing worker, solver and c5 source strings plus the base64-encoded compressed bank, in 2048-character input lines terminated by END_LRA_AUDIT through a PTY. It invokes no Lean compiler and no SMT solver. It checks the solver-generated finite records independently against a separately implemented literal canonical adjacency and exact integer/rational arithmetic. The recorded replay completed in 1.16 seconds.
