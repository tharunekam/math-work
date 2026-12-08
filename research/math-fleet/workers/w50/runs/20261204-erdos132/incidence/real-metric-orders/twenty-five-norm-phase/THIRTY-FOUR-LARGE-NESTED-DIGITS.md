# The 24-, 25- and 26-site digits in the 34-extra triple profiles

All nine root triples in the table are excluded, including the alternatives with ten inner colours. The large digit B must use every available ordinary hue, since the small digits together contribute fewer than L=38 edges at any single distance. It also realizes D. With only nine global inner hues, omission leaves at most eight, impossible for m≥24 by g(8)=19. With ten, omission leaves a nine-distance B. The endpoints of its own Euclidean diameter are in strictly convex position, so there are at most 2·9+1=19 by Altman's convex distance bound. By the plane diameter theorem applied to these endpoints, that ordinary hue has at most nineteen occurrences in B, contradicting the lower bound Q≥24 below. This argument uses no unrestricted nine-distance classification.

The small roots are equilateral-free: the outer cap is at most nine and m>floor(q²/4) for the actual outer cross cap q. The two-pin direction lemma from THIRTY-TWO-TWENTY-FOUR-SITE-PROFILES.md applies. The triangle-free unit upper bounds at 3–9 sites are 2,4,5,7,9,12,14, with the nine-site proof in TRIANGLE-FREE-NINE-UNIT.md. Thus each ordinary hue in B has at least the indicated Q. E is the total root-internal mass, Dcap=E−(K−1)L, and U=E−(K−2)L−1 where K is the total inside palette.

Run `node nine-hue-inner-quotas.mjs m Q Dcap U K`, with each JSON output passed to `node nested-cross-palette-quotas.mjs output.json 7`.

|a,b,m|K|Q|Dcap|U|scalar|fixed palette|marked triangles|small-support rows|terminal child sizes|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
|3,8,26|9|24|52|89|394|112|83|44|none|
|3,8,26|10|24|14|51|370|89|64|46|none|
|4,7,26|9|25|48|85|307|77|52|17|none|
|4,7,26|10|25|10|47|258|41|17|14|none|
|4,8,25|9|22|30|67|441|133|103|59|5,5,5,5,5|
|4,9,24|9|20|14|51|470|160|130|96|4,5,5,5,5|
|5,6,26|9|26|46|83|228|62|43|9|none|
|5,6,26|10|26|8|45|156|25|5|5|none|
|5,7,25|9|24|27|64|263|72|51|16|5,5,5,5,5|
|5,8,24|9|21|10|47|334|79|50|39|4,5,5,5,5|
|6,6,25|9|24|26|63|263|72|51|16|5,5,5,5,5|
|6,7,24|9|22|8|45|223|35|8|6|4,5,5,5,5|

The 26-site ten-hue case with D present is the only one where child support ≥16 needs an additional test. If two or more hues are deep, the first transversal would use ≤8 top colours, impossible at size sixteen in a repeated chart. If only D is deep, see CONGRUENT-SEGMENTS-AND-OCCUPIED-SUPPORT.md: ≥16 children would require ≥10 cross hues from the marked D pairs or the distinct transversal, and ≤15 would give ≥11 doubled digits. A diameter triangle without any disjoint D-edge gives 24 children, also excluded. For the nine-hue cases, at least sixteen children already need nine top colours; an all-distinct 24- or 25-site chart requires at least ten. The large child-support rows after the scalar grade, if any, all have two deep colours, a child of at least four sites, and ≥4 children containing the short segment for K=9 or ≥6 such children for K=10. The new four/six marked bounds exclude both.

Both terminal child patterns consist of five children of size ≥4. They require at least three cross colours per represented first norm, hence must occupy the full affine line, the only five-digit support with just two represented norms. Both banks have exactly three colours. No five-site child may be a regular pentagon: all points in the two neighbouring digits of one bank would have three common radii from the pentagon, yet their combined size ≥8 exceeds the six-pin maximum in REGULAR-PENTAGON-THREE-RADII-PINS.md.

In (4,5,5,5,5) the deep mass is 46 and Q≥20. In (5,5,5,5,5) it is 50 and Q≥22. At most six D edges occur in each. Every five-site child uses D, since an ordinary two-distance five-set is a regular pentagon; hence some five-site child has exactly one D edge. Removing one endpoint gives four sites on the ordinary two levels. Their stable squared ratio is 3 or the pentagonal ratio, the square excluded by torsion. At the pentagonal ratio the five-site one-D deletion is impossible by THREE-DISTANCE-PENTAGON-PAIRS.md. At ratio 3, run `node seven-lattice-one-longer-distance.mjs 5 1 --one-three`: using two ordinary anchors among the three D-free vertices, the only possible exceptional squared value is 4. Thus all children draw from the fixed palette (1,3,4).

The two-circle catalogue `three` in classified-inner-spectra.mjs gives the five-site rows (7,2,1), (6,3,1), (6,2,2), (4,4,2) when a disjoint D-edge excludes an odd D cycle. The four-site greatest possible middle-colour count is three. With four five-site children and at most six D edges, their total middle-colour count is at most 3·4+2, hence ≤17 including the four-site child, below twenty. With five five-site children the corresponding total is at most 3·5+1=16, below twenty-two.