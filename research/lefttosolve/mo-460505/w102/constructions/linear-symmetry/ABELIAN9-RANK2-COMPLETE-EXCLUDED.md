# Every order-nine linear stabilizer is excluded

## Scope and result

In the regular F3^7 translation model with line size 3 and plane size 27, the full linear automorphism group has order dividing 3. This is a conditional result about the translation model, not a resolution of the unrestricted registered MO 460505 existence statement.

Use the previously published local and global conditions: the 112 short projective directions form a cap; the 109 three-dimensional vector hosts each contain four short directions and nine nonshort directions; the nonshort directions partition among these hosts. A common fixed host H is mandatory in the remaining elementary abelian order-nine case. It meets every other host in at most one vector dimension, and every nonshort direction of H belongs to H alone.

The prior results exclude order 27, cyclic order nine, elementary abelian order-nine groups with distinct fixed hosts, and the common-host quotient-rank-one case. The common-host quotient-rank-two normal forms (75f56b2660abac7897aec80406c6ee7edd0ffb6d) reduce the remaining cases to (b,d) in {0,1}^2, with (1,0) already excluded by a bare cap census.

## 1. A further equivalence of the normal forms

Let F=F9, let V=F x F3 x F x F with coordinates (u,v,k,t), and let E consist of the nine linear maps
    T_a(u,v,k,t)=(u+ak-a^2t+b a^3t, v+Tr(d a^3t), k+at,t)
for a in F. The common fixed host H is t=k=0.

For e in F, perform the invertible F3-linear triangular coordinate change
    (u',v',k',t')=(u+e v,v,k+e d^3 t^3,t).
Since Tr(d a^3t)=d a^3t+d^3 a t^3, substituting into the action gives exactly the same normal form with b'=b+ed and d'=d. In particular (1,1) is equivalent to (0,1) by e=-1. Thus it suffices to exclude (0,0) and (0,1).

## 2. Exhaustive normalized cap domain

All exterior shorts have t nonzero: for t=0 and k nonzero, the orbit under a nonidentity T_a is collinear. Every exterior short orbit has nine directions and admits a unique k=0 representative with t normalized to one of 1,i,1+i,1+2i (F9 encodings 1,3,4,7). The 108 orbit labels are 27j+3u+v, where j is the chart index and u is the F9 encoding real+3*imaginary. A candidate cap comprises exactly twelve of these exterior orbits, together with one four-point projective quadrangle in H. There are 234 H quadrangles, as obtained by direct enumeration of all four-subsets of the thirteen projective H directions and rejecting every collinear triple.

The shears (u,v,k,t) -> (u+U(t),v+W(t),k,t), where U:F->F and W:F->F3 are arbitrary F3-linear maps, commute with E and fix H pointwise. Two distinct occupied t charts are linearly independent over F3. One arbitrary selected orbit in each of the first two occupied charts can therefore be sent to its chart's zero (u,v) label. If only one chart is occupied, normalize one selected orbit to zero in that chart. Exhaustively process all four possible single-chart choices and all six ordered-by-index chart pairs, requiring the zero labels, forbidding earlier or intervening occupied charts, and allowing all later charts. This covers every cap without requiring uniqueness of the normalization.

The verifier expands every exterior orbit into physical projective directions. For each unordered physical pair x,y it tests both remaining line directions norm(x+y) and norm(x-y). A third exterior direction forbids the corresponding one-, two-, or three-orbit set. A third direction in H forbids that H short if both exterior orbits are selected. No other type of collinear triple can occur: two H points span a line in H, so any third exterior point is outside their span. H quadrangles have already been checked. The search adds one orbit at a time, preserving all pair/triple restrictions and an H-direction mask that must contain some quadrangle. Reaching twelve orbits enumerates all compatible H quadrangles. The only size pruning is selection size plus available labels being less than twelve. All discarded nodes thus violate necessary conditions.

Two independent executable enumerations agree:
| (b,d) | visited nodes | exterior twelve-sets | combined normalized cap rows |
| --- | ---: | ---: | ---: |
| (0,0) | 1,073,769 | 29,160 | 262,440 |
| (0,1) | 273,491 | 3,240 | 29,160 |

All surviving rows occupy all four charts. Their exterior chart populations are (4,4,2,2) or (2,2,4,4). The combined domain may include noncomplete caps; exclusion of the larger domain is sufficient.

## 3. Verified linear equivalences

Within b=0, diagonal changes
    (u,v,k,t) -> (lambda^2/mu u, epsilon v, lambda k, mu t)
with nonzero lambda,mu in F and epsilon in F3* conjugate the action to parameters b'=0 and d'=epsilon d mu^2/lambda^3. For d=0 all such maps preserve the parameter class. For d=1 use precisely lambda^3=epsilon mu^2. Field Frobenius on the three F coordinates also preserves both classes. For d=0 the additional shears u -> u+e v preserve the action. Each is invertible linear and preserves H. The executable checks explicitly that its chosen generators induce bijections on all thirteen H directions and all 108 exterior orbit labels, agreeing with the images of every physical exterior point.

After any map, normalize again by the previous chart shears using a selected orbit in each of charts 0 and 1. Also include every normalization obtained by choosing any pair of selected roots in those charts. Traverse the finite normalized row domain by these explicit invertible maps. Only actual mapped rows are added to a class; every row is visited exactly once, and its representative is equivalent by a composition of the exhibited transformations. Full classification under arbitrary GL(7,3) is not required.

The independent C++ implementation uses all allowed scalar maps plus Frobenius and two shears; the JavaScript implementation uses a smaller generating set. Both produce the same class-size distributions:
    (0,0): 65 representatives; 1 class of size 360, 10 of size 1440,
           22 of size 2880, 32 of size 5760 (sum 262440).
    (0,1): 183 representatives; 1 class of size 40,
           182 of size 160 (sum 29160).

## 4. Every representative fails the mandatory host condition

For each of the 248 representatives find a nonshort exterior projective direction r such that every possible four-short vector host through r contains a nonshort direction of H. For a candidate host P through r, its four short points span P; hence two of them have independent images in P/<r>, and P=span(r,x,y) for some pair of short directions x,y. Enumerating all unordered short pairs and discarding dependent triples with r is therefore exhaustive. For every independent triple, the thirteen directions of P are four directions of span(x,y) and nine directions of r+span(x,y). Count the directions belonging to the cap. Retain exactly-four-short subspaces and deduplicate by their sorted direction sets. Each such P containing a nonshort direction of H is forbidden since r is exterior to H.

A C++ replay enumerates hosts from triples of shorts, their full E-orbits, and nonshort incidence coverage. All 248 representatives have an uncovered direction and fail at the root. A separate NumPy pair-span verifier checks every representative, starting from the C++ uncovered directions, and finds precisely 55 candidate hosts at a witness direction in every case; all clash with H. An independent JavaScript replay regenerates the normalized cap domain and equivalence classes and finds its own witness direction for every representative using the direct pair-span argument, without host orbit exact-cover assumptions. It too finds exactly 55 candidate hosts, all forbidden, in all 248 cases. This is 13,640 distinct candidate-host incidences across the representative witnesses, with no deferred classes.

## 5. Reproduction and conclusion

Run:
    node rank2_complete_replay.js 0 0
    node rank2_complete_replay.js 0 1
Published independent JavaScript source: dab0f9ce3115f55c5e53f17921eb4946028dca88, blob 26cb11a77adf5cd09ade4b39601369b938285c5f; exact read-back verified.
Immutable executed receipt for (0,0): 115a3bccab083a97507106f396eaa4a6bf550e6f.
Immutable executed receipt for (0,1): 5cba341e254edcc8c93d8cea2304ec54dc15d525.
Both include every representative, its uncovered r, its candidate count and its class multiplicity. The JS source was reloaded by its immutable blob and invoked directly for both cases. The independent C++ and NumPy sources, intermediate normalized-domain files, representative tables and execution receipts are locally archived.

This exhausts the common-host rank-two parameter family. Combined with the earlier exclusions of all other order-nine possibilities and the prior bound on the linear group, the full linear stabilizer has order 1 or 3. No unrestricted translation construction is excluded by this alone, and asymmetric or order-three cases remain open. This does not claim a new Lean-kernel theorem, a complete registered proof, a desk submission, or any upstream landing. It changes no hosted signed-placement reservations.
