# No two five-point quotient cells in the conditional Q=428 section

**Scope.** This result is conditional on the regular ternary translation model, Q=428 histogram (9,1,23,4), weight-twelve anchor p outside the rank-six modular support R, weight-two point y outside U, and inside quotient distribution (3,2,2,2). It uses the twelve explicit inside rosters embedded in verify-two-high-cells.py; these are the earlier conditional covering list, not a new unrestricted classification. It does not prove the registered MO 460505 statement. No signed Bose interval or W124 work is used.

**Theorem.** For each of the twelve rosters, it is impossible for two different affine cells modulo U to each contain exactly five of the eighteen selected outside positive points. Together with the earlier six-point exclusion, at most one cell can have size five.

## Necessary finite tests

Normalize outside shorts to p+r, with r in R. Let S be the 19 inside positives and D the four maxima A and five inside media T (nine universal neighbors). U is the span of A. The six contained hosts own 54 ordinary points of R, denoted F0. The 48 compulsory crossing hosts with two inside positives have distinct labels {a,b}; their 96 inside ordinary secant points are denoted F1. Each label must occur exactly once, with two outside shorts r,t in the affine cell r+span(a,b), where t-r=±a±b. Its other affine points are ordinary. These are the prior exact incidence identities.

A selected exterior projection [r] must avoid S and F0 union F1, because [r] is on the anchor secant. The affine vectors r±d for d in D must be ordinary, and each is owned by the residual host containing r and d. In particular none can be 0 or ±s for s in S, which are anchor-owned or short. Two selected outside points cannot have opposite projections or lie on a short secant. If two of their compulsory affine ordinary endpoints coincide, uniqueness of ownership forces the corresponding residual host to coincide. That host must be a two-inside crossing host with the identified label. More than one label, or an inadmissible affine cell, is impossible. This defines the candidate graph and its forced edges.

For any selected third point u not one of the two endpoints of a forced edge rt, the forced affine cell cannot contain u, -u or u±d for d in D. Its direction cannot contain [u]. The cell already has its two outside shorts, and all the prohibited ordinary points have anchor or other compulsory ownership. Two disjoint forced edges must have different labels and disjoint affine cells. Their hosts would otherwise either have four exterior shorts on a two-exterior host, or share an ordinary point.

The remaining triple tests are as follows. A zero sum r+t+u violates the cap. A different signed dependency among the three projections forces all three outside pairs unused: after relabeling r+t=u, the unused secant endpoints are -u, [r] and [t], respectively, each anchor-owned. If [r+t+u] lies in D, then the affine ordinary endpoint -(r+t) equals u-(r+t+u), a compulsory endpoint of u. Any used outside pair among the three must therefore lie in the one-inside host through all three and that direction. Such a host exists only for one of the three T points in the contained pair hosts. Its direction span(t-r,u-r) must avoid every other S point and F0 union F1, and its affine cell must avoid 0, ±S and -r,-t,-u. A failure means all three outside pairs unused. An unused forced edge is contradictory. In particular [r-t] in F0 or [r+t] in S already makes an outside pair unused. The program only uses these conditional unused-pair contradictions when at least one pair is forced.

Each actual five-point cell code is thus a five-subset of its candidate cell passing all graph, triple and quartet tests. Enumerate all such codes, and every unordered pair on different quotient cells. A true pair must have a union X of ten points passing all mixed tests. No prior five-code support or capacity table is required for the independent replay.

For a fixed X, every other selected point must lie outside these two full cells and pass all graph, triple and quartet tests jointly with X. Enumerate the resulting candidate set Y including X. If |Y|<18, reject. Otherwise enumerate every fixed-label option with both endpoints in Y, rejecting any option whose ordinary ownership conflicts with a point of X outside its endpoints. Require the option endpoints and X together to pass all mixed graph, triple and quartet tests. Every actual host of that label would be among these options. Hence an empty option domain for any one label is a contradiction. These are necessary checks, not sufficiency conditions.

## Exhaustive result

For group I (records 0,2,5,6,9,11), each record has 422 five-point codes and 990 compatible unordered code pairs. Exactly 30 fail the 18-point candidate count; the other 960 fail a compulsory label domain. For group II (records 1,3,4,7,8,10), each record has 548 codes and 968 compatible pairs. Exactly 28 fail the candidate count; the other 940 fail a compulsory label domain. All **11,748** compatible pairs across the twelve records are excluded. None requires a matching-packing search, numerical optimizer, or solver status. The result independently recomputes the entire five-code domain and is stronger than replaying only the 4,008 pairs of previously supported five-codes.

The earlier locally verified occupancy tables contained 1,758 or 346 profiles with two size-five cells per respective record, and none with three. All of those profiles are therefore impossible. The other 195,568 and 157,536 profiles per record are not excluded by this new condition. These are only necessary profiles.

## Reproduction and immutable receipts

The self-contained NumPy/Python verifier is in source commit 637230a5a09ce2aca9e27e5fd3f61ee884a73395. Its Git blob 243725de7f45b9a881c866e64b103ebabddd44a6 matches the locally executed bytes; SHA256 a27bec01299996097fd81b72e1504c0883038af69d4ee125b079075d93d44d6e. The C++ all-pairs replay independently regenerated the full graph, forbidden triples, quartet list, code capacities and crossing options with scalar ternary arithmetic. It matched the following totals on every record. Python independently generated all five-codes from the inside coordinates and used on-demand physical ownership rather than C++ quartet tables. Run OPENBLAS_NUM_THREADS=1 python verify-two-high-cells.py (or specify zero-based record numbers as arguments). All arithmetic relevant to the proof is integral.

Combined stdout (record, five-codes, compatible pairs, candidate-count failures, empty-label failures):
```
0 422 990 30 960
1 548 968 28 940
2 422 990 30 960
3 548 968 28 940
4 548 968 28 940
5 422 990 30 960
6 422 990 30 960
7 548 968 28 940
8 548 968 28 940
9 422 990 30 960
10 548 968 28 940
11 422 990 30 960
```
Combined stdout SHA256 236cfe237142c6612a8dab6b5a6e3102046efca8641eef98e8ba94e3fe443f4a. First Python traversal was interrupted after records 0–5 by the execution timeout; the remaining six records were run as three disjoint two-record traversals, all producing their rows. The argument-only entry point was added for those traversals. The C++ traversal finished all records. Frozen preceding archive SHA256 84b439373cdbf80b57596867cfcad12d0f64280f9f113e4460c6652561e10445; all of its listed checksums passed.

No Lean-kernel verdict, complete root proof, upstream filing or merge is asserted. The previous generation-16 central lease is expired and its existing guarded renewal 47776755017 remains queued at the latest read; no competing registry write or signed reservation is made. Constructive successor 47651743814 has three successful waves and a queued fourth. The official problem desk remains inaccessible. The remaining outside completion with at most one high cell is open.
