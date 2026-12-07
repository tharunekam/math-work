# The remaining joint linear relaxation and two-pencil bound

Under the unsplit \(D_{112}=1637\) hypothesis, the 37 known long triples each require a host. The 13 projective points of two distinct selected hosts are either disjoint or meet at a common short point. Enforcing simultaneous compatibility of a candidate's four short points with each required host domain rejects 45,324 further underlying planes and 521,456 local unsigned patterns in one round. None of the 1,095 native geometric models is removed. There remain 118,926 ambient planes, including 117,831 planes with no prescribed long support. Starting from the seven cap-secant restrictions and the bare \(D_{765}\ne237\) proof, projection removes a further 234 signed families, bringing the conditional master to 908,095 cells. [Signed master](D112-joint-projection.json) · [Independent reconstruction](D112-joint-replay.json)

## Full span

Let \(C\) be the 904-dimensional ternary vector space spanned by all projective plane indicators. In every viable candidate column, the four points of each of the 37 original long supports have equal incidence. All four projective points of a long support are nonshort and therefore lie in their unique common vector host. The nine long directions of the compulsory host also have equal incidence. These prescribed identifications give exactly 113 independent equations on \(C\). An independent 904-column basis of \(C\) verifies their independence directly.

All 118,926 remaining columns satisfy the equations. Gaussian elimination on the full restricted list gives rank 791. Consequently they span **exactly** the subspace of \(C\) cut out by those 113 equations. There are no further independent ternary linear equations vanishing on this frozen candidate list. The all-one target lies in the span, and the same compulsory host is the only coloop. Its column is required with coefficient one. Direct comparison of the 1,093 point incidence lists also finds that the stated identifications account for all equal lists. [Rank and coloop audit](D112-joint-rank.json) · [Equality calculation](D112-joint-equalities.json)

## Every pair of ordinary obligations can be met away from a trial plane

Remove the two support lines carried by the single compulsory host. The remaining 35 support lines have pairwise disjoint vector two-spaces \(U_g\) in \(\mathbb F_3^7\). Every candidate host for one of these support lines is disjoint from every other such support line. Every one of the 117,831 off-support candidate planes \(P\) misses all 37 support lines. These hypotheses are checked directly on the complete candidate set.

The possible vector three-spaces through \(U_g\) are parameterized by the projective points of \(\mathbb F_3^7/U_g\). Since \(P\) misses \(U_g\), it excludes at most 13 of them by intersection. Indeed its image in the quotient is a projective plane of 13 points.

A sharper bound applies to a candidate host \(Q_g\) for another support. Fix two distinct ordinary supports \(U_g,U_h\) and let \(W=U_g+U_h\), a vector four-space. Candidates \(Q_g=U_g+\langle a\rangle\) and \(Q_h=U_h+\langle b\rangle\) each miss the other's support, so \(a,b\notin W\). The two planes meet precisely when the projective images of \(a,b\) in the vector three-space \(\mathbb F_3^7/W\) coincide. If the images differ, the sum of the two planes has dimension six. If they agree, the sum has dimension five. For fixed \(Q_g\) there are at most nine possible \(Q_h\) of its color. A one-dimensional projective point in the quotient lifts to exactly \(3^{\dim(W/U_h)}=9\) projective points modulo \(U_h\) outside \(W/U_h\). The observed maximum over the actual candidates is nine.

The smallest of the 35 candidate domains has size 21; the second smallest has size 23. For any pair of ordinary obligations and any off-support \(P\), choose \(Q_g\) in the smaller domain disjoint from \(P\). At most 13 choices are forbidden, leaving at least eight. In the larger domain at most \(13+9=22\) candidates intersect \(P\) or \(Q_g\), so there is a \(Q_h\) disjoint from both. Each witness carries an allowed short quadrangle and signed local pattern. The compulsory host has already been handled at the preceding intersection stage. Thus this pairwise disjointness requirement holds for all 595 pairs, for each of the 117,831 off-support planes. This certificate allows subsequent work to target at least three ordinary obligations or constraints beyond pairwise plane intersections. [Direct finite check](check-two-pencil-bound.py) · [Per-group sizes and maximum](D112-two-pencil-bound.json)

## Replaying this stage

Decode the `bitmask_zlib_base64` field of the preceding `D112-cap-master.json` as base64 and inflate it with zlib to create `prior-cap.bin`. Build the ambient census executable using the instructions in this directory. The following commands regenerate the complete host universe, the signed projection and the independent checks from the same frozen inputs.

```sh
./census prior-cap.bin D112-signed.txt joint.u16 joint-cells.u16 D112-compulsory-host.txt --joint-hosts
python project-host-carriers.py joint-cells.u16 prior-cap.bin D112-signed.txt projected.json
python verify-joint-hosts.py prior-cap.bin D112-signed.txt D112-compulsory-host.txt projected.json
python classify-host-row-equalities.py joint.u16 D112-signed.txt D112-compulsory-host.txt joint
python check-two-pencil-bound.py joint.u16 D112-signed.txt D112-compulsory-host.txt
```

The coordinate order, candidate count, and SHA-256 digest of the unsigned little-endian `joint.u16` list are also independently recorded in [the rank certificate](D112-joint-rank.json).
