# Every prospective 133-point Steiner plane space needs at least 977 distinct direction supports

Fix a point O. Use the ternary convention of MO-460505: every pair determines a three-point line, every noncollinear triple determines a 13-point Steiner plane, and each such plane is closed under taking the third point on a line. The 66 lines through O are the directions. This note gives necessary conditions independently of any catalog of direction designs. The sibling archive `../projected-support-lower-bounds/` contains the original 977 and 1,188 bounds. This packet independently reproduces those counts and gives the pair and triple weights, support separation, and multi-plane intersection restrictions.

## Physical counts and projected triples

The 143 planes through O give a Steiner 2-(66,6,1) design D on directions. Indeed, two different rays through O span a unique plane, which meets six rays. A physical line lies on 13 planes: its 130 exterior points are partitioned into sets of ten according to the plane they span with that line. There are 2,926 physical lines. Counting line-plane incidences, with 26 lines per plane, gives 1,463 planes, of which 1,320 avoid O.

A plane P avoiding O uses 13 distinct directions: two endpoints of any one ray would span O. Write S(P) for this 13-subset. For every block B of D, the associated root plane meets P in zero points, one point, or a whole three-point line. Two different planes containing a noncollinear triple would be equal, so these are all possibilities. Consequently |S(P) ∩ B| is 0, 1, or 3. The 26 three-point intersections are an STS(13) on S(P), since every direction pair of S(P) is together in a unique block of D.

The multiset of S(P) is a 2-(66,13,48) design. For each direction pair there are four physical endpoint pairs, each spanning a line contained in 12 planes outside O. An exterior plane supplies exactly one endpoint assignment for that direction pair. One direction occurs 260 times. Three directions outside every block of D occur together exactly eight times, once for each choice of physical endpoints. Three directions in one block B occur together exactly 12m times, where m is the number of transverse physical lines on those directions in the root plane for B.

## Support multiplicity and separation

At most two exterior planes have the same S. For three planes on S, the pigeonhole principle on the two endpoints of each ray gives at least 13 pairwise agreements summed over the three plane pairs. Each pair agrees at most three times, giving at most nine. Thus each support has weight one or two. Also each triple of directions outside every block of D occurs in at least four distinct supports.

Any two different supports S,T have at most nine common directions. Put d = 13 − |S ∩ T|. Call a pair of common directions broken if its third point in the induced STS on S is outside T. The unique direction block through that pair has a third T-point as well. The S-third and the T-third must both lie outside the intersection. The map from broken pairs to ordered pairs in (S ∖ T) × (T ∖ S) is injective: the images determine their common direction block, whose intersection with S already specifies the two common points. Hence there are at most d² broken pairs. On the S-side each removed direction is in six triples and at most d−1 of those triples use another removed point. Each of the remaining triples supplies a distinct broken pair. Thus d(7−d) ≤ d². Since d is positive and integral, d ≥ 4.

## Three exterior planes share at most seven directions

For three rays U of a six-ray root plane, let m(U) denote the number of transverse lines on exactly these rays. Each ray lies on ten transverse lines and each ray pair lies on four. Inclusion-exclusion among the twenty transverse lines gives m(Uᶜ) = 20 − 3·10 + 3·4 − m(U) = 2 − m(U). Thus each projected triple in a root plane admits at most two physical lines.

Take three different exterior planes and suppose that eight directions A occur in all three. Within the STS projected from the first plane, A contains at least four complete triples. Indeed, let a count the triples entirely on the complementary five directions, and b the triples entirely on A. Inclusion-exclusion among the 26 triples, using six triples through each point and one per pair, gives a = 26 − 8·6 + 28 − b = 6 − b. At most two triples fit on five points: three different triples meet pairwise in at most one point and therefore use at least six points. Thus b ≥ 4.

All b triples occur in the other two planes' projections as well: each is the intersection of its root design block with the projected support, and all three directions belong to each support. Each such triple permits at most two distinct physical lines, so at least one pair among the three physical planes shares its line. Each pair of distinct planes shares at most one physical line, and different projected triples require different physical lines. The three plane pairs can account for at most three triples. This contradiction proves the seven-direction bound.

Consequently, a support with two lifts meets every different support in at most seven directions. Every eight-direction subset belongs to at most two exterior planes counted with multiplicity. More generally, any seven-direction set is contained in at most four exterior planes. Indeed, if it occurs at all it contains a projected triple: inclusion-exclusion gives b = 5 − a, where a is the number of lines on the complementary six points. Five triples on six points would cover all fifteen pairs and give each point the nonintegral replication 5/2, so a ≤ 4. For the resulting projected triple there are at most two physical lines; a fourth direction outside it has only two endpoints, and a line plus an endpoint off it spans only one plane. This gives four possibilities.

## Paired exterior supports and opposite lines in each root plane

Call two transverse lines of a root plane opposite if they use the same three rays and choose different endpoints on each of the three rays. Suppose P,Q are the two exterior planes on the same support S. Their common physical points constitute zero points, one point, or one three-point line. Each STS triple on S that avoids all their agreement directions gives opposite physical lines in its root plane. For zero agreements there are 26 such triples. For one agreement there are 20. For a shared line, the three agreement points lie on a single projected triple. Precisely 16 triples hit those points, the common line plus five further lines through each of its three points. The other ten supply opposite pairs. Thus every doubled support yields at least ten distinct incidences with a root plane and a pair of its opposite lines.

For any one opposite pair {L,L′} in a root plane, at most 12 doubled supports can yield such an incidence. Fix L. Each doubled support in question chooses an exterior plane on L, and its support identifies the doubled pair. There are exactly 12 exterior planes on L.

In every rooted STS(13), at most two direction triples carry opposite lines. Each such direction triple carries just one opposite line pair. The following finite enumeration proves the first assertion and also gives all local possibilities. An additional line on the same directions as an opposite pair would have to differ in at least two places from each member of the pair, which is impossible for three binary coordinates.

| Empty triples | Single line | Two opposite lines | Two other lines | Three lines | Four lines | Labeled rooted completions |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 12 | 1 | 3 | 0 | 0 | 30,720 |
| 6 | 8 | 2 | 4 | 0 | 0 | 23,040 |
| 4 | 12 | 0 | 4 | 0 | 0 | 46,080 |
| 6 | 8 | 0 | 6 | 0 | 0 | 15,360 |

The six ray pairs are fixed and labeled. A transverse line chooses one of 20 triples of rays and one of eight sign assignments, giving 160 candidates. The 60 pairs of physical points on different rays must each appear exactly once. The verifier branches on an uncovered physical pair with the fewest available candidates and tests each candidate containing it. Choosing a row removes every row sharing a covered physical pair. Thus the branches are exhaustive and disjoint, and each depth-20 leaf gives exactly one completion. The 115,200 leaves, covering all 1,070,567 visited nodes including dead ends, produce the displayed table. Reproduce directly using Node.js with `node rooted_sts13.js`. No external data or packages are required.

If T is the number of doubled supports, the incidence count gives 10T ≤ 143 × 2 × 12 = 3,432. Thus T ≤ 343. With 1,320 exterior planes and multiplicities one or two, there are **at least 977 distinct 13-direction supports**. At least 634 of these must have multiplicity one. The pair and triple weights, 0/1/3 root-block intersection rule, and at-most-nine intersection between different supports give simultaneous restrictions. The local inequality m ≤ 2 has an elementary check. In the multiset of the 20 transverse triples of directions, a fixed ray appears ten times and a fixed ray pair appears four times. For a three-ray set U, inclusion-exclusion gives m(Uᶜ) = 20 − 30 + 12 − m(U) = 2 − m(U).

## Choosing the root gives at least 1,188 supports

Reroot each completed physical STS at all 13 of its points. In each case, the involution on the other twelve points sends v to the unique third point on the line from the new root to v. For each of the twenty lines avoiding the root, test whether its three involution images form a line. Divide the count by two, since the involution exchanges the two lines of an opposite pair.

| Points having 0 opposite pairs | Points having 1 | Points having 2 | Completions in the fixed labeling |
| ---: | ---: | ---: | ---: |
| 6 | 4 | 3 | 99,840 |
| 13 | 0 | 0 | 15,360 |

Thus a whole physical plane has either ten opposite pairs summed over its possible roots or zero. This conclusion applies to every plane because any STS(13) can be labeled with root and rays as in the enumeration. Let N denote the number of the 1,463 physical planes having ten. For a point O let T(O) denote its number of doubled exterior supports. Sum the preceding inequality over all 133 possible roots. Each physical plane of the first kind contributes at most 12 × 10 on the right-hand side, giving

**Σ_O T(O) ≤ 12N ≤ 17,556.**

Some root has at most 132 doubled supports and hence at least **1,188 distinct supports**, including at least 1,056 of multiplicity one. In fact the mean number of distinct supports is at least 1,320 − 12N/133. If N = 0, the 1,320 supports are all distinct at every root. The verifier computes both tables from the explicit line sets. These are necessary conditions for existence of the full space.
