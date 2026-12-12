# No-common-host weight-21 sections: special-host saturation

Continuation of CHART-INCIDENCE.md in the conditional W102 regular ternary translation model. Original geometric model and ownership remain W102's and the cited earlier contributors'. This argument does not apply to unrestricted MO 460505.

**Theorem.** If R=<s,t> has weight 21 and no host contains both labels, then:
* The internal weights are (10,11). There are exactly 87 mixed quotient charts, with one mixed short of weight one in each. Every other exterior short has weight zero.
* Exactly two exterior shorts have no labelled host. They are distinct, and each lies in a different one of the two exceptional hosts meeting R. Every other exceptional host consists, as to its four shorts, entirely of mixed shorts.
* The two special hosts each project to a quotient line with three mixed charts and one neither-labelled chart; among the three mixed charts exactly one contains two shorts, the mixed short and the special host's unique unlabelled short. The two neither-labelled charts are distinct and the two double-short charts are distinct.
* There are 2 <= U <= 5 neither-labelled charts and at least 22 pure charts with all three parallel labelled lines.

## Proof

Use the notation and incidence results in CHART-INCIDENCE.md and README.md. In particular q=85+R0, 85<=q<=87, where R0 counts unlabelled exterior shorts. Every mixed chart has a distinct mixed short, with r(x)=2 and w(x)>=1. The exterior weight sum is 87. Therefore at most 87-q units of weight are available outside the mixed shorts.

The two nonshort projective points of R each lie in a unique host. Neither host can contain either label, because then it would contain R. These hosts are distinct, since a host containing both nonshort points of R would contain R. Call them H1,H2, the special exceptional hosts. Each meets R precisely at its designated nonshort point. Projecting through R sends each special host onto a projective quotient line with four charts; within each chart the host contributes an affine line parallel to its nonshort point of R. These two directions are distinct from each other and both labels.

In PG(2,3), a four-point cap and a noncap center have short counts on the four lines through the center, up to permutation, either (0,1,1,2) or (0,0,2,2). Indeed the six secants each contain two noncap points. Three pairs of opposite secants have three distinct diagonal intersections, each lying on two secants. No noncap point is on three secants, since secants through such a point have disjoint cap endpoints. The remaining six secant incidences therefore occur at six distinct other noncap points, exhausting all nine noncap points. The center is on one or two secants, and there are four cap points in total. This proves the two profiles. Applied to a special host, it shows that its number d_i of double-short charts equals its number of zero-short charts, with d_i in {1,2}.

A chart in which a special host has no short cannot meet any labelled host: the special affine line and any labelled affine line have different directions, so meet in a projective point common to distinct hosts. Unique nonshort ownership forces that intersection to be a short. For exactly the same reason, a zero-short chart of one special host cannot meet the other special host. Their zero-short chart sets are disjoint, and all belong to the U neither-labelled charts. Hence U>=d_1+d_2.

The two special hosts' double-short chart sets are disjoint as well. Every quotient chart contains at most two exterior shorts (README.md), and two distinct hosts cannot share two shorts. Thus there are d_1+d_2 distinct double-short charts.

In a double-short chart of a special host, either there is an unlabelled short or both shorts are labelled. In the second case the chart cannot be mixed: a mixed chart has exactly one labelled short, because both labelled lines already contain the unique common mixed short and no labelled line can contain two exterior shorts by the cap property. The chart must therefore be pure, with at least two labelled lines. It cannot contain three labelled lines: the special line intersects three parallel lines in three distinct points, each forced to be short, contradicting the cap property. Hence it is a pure two-line chart, with both shorts having positive weight, since each belongs to both a labelled host and a special exceptional host, and d(x)=1+3w(x).

Let D count these double-short charts with both shorts labelled. The other double-short charts each consume at least one unlabelled exterior short, all distinct by the distinct-chart result. Therefore
    D >= d_1+d_2-R0.
The D charts each consume two units of exterior weight outside mixed shorts, all distinct, so
    2D <= 87-q.
Combining with R0=q-85 and d_1+d_2>=2 gives
    2(87-q) <= 2D <= 87-q.
Thus q=87, R0=2, D=0, d_1+d_2=2. In particular each special host has profile (0,1,1,2).

The 87 mixed shorts exhaust the exterior weight sum, each with weight exactly one. Each of the two double-short charts contains at least one of the two unlabelled shorts, so each contains exactly one and these exhaust the unlabelled set. Each remaining short of a special host is labelled; a pure labelled short has weight zero and host degree one, so cannot belong to an exceptional host. Consequently every such remaining short is mixed, and the double-short chart is mixed too. All three occupied charts of each special host are mixed. The two unlabelled shorts have weight zero, hence host degree one, already used by their special host. All pure labelled shorts likewise have degree one, already used by their labelled host. Every nonspecial exceptional host therefore has four mixed shorts.

Finally, the previous inequality 3U<=103-q gives U<=5. The special zero-chart bound gives U>=2. The previous full-pure-chart inequality F>=18+2U gives F>=22. This completes the proof.

## Verification and scope

special-hosts.mjs exhaustively enumerates all 234 four-caps in PG(2,3) and all 2,106 noncap centers. It finds 1,404 profiles (0,1,1,2) and 702 profiles (0,0,2,2). Its integer relaxation examines 336 rows and retains precisely the four rows q=87, d_1=d_2=1, D=0, U=2,3,4,5. These are arithmetic possibilities, not examples of geometries.

The projective proof above is written mathematics; the accompanying arithmetic Lean declarations are not a formalization of the geometry. Independent owner review remains required. No changes to constructive reservations or registered proof publication.
