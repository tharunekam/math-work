# Square-containing configurations with a seven-distance budget

Normalize the square to S={1,i,−1,−i}, with old squared lengths 2 and 4. Suppose there are sixteen distinct real planar sites with no three collinear and at most seven global positive distances. The four lines x=0, y=0, x=y and x=−y contain all perpendicular bisectors of seed chords. The first two lines are occupied by opposite seed pairs and cannot contain another point. Each remaining diagonal admits at most two new sites, so at least eight of the twelve added sites are off every symmetry axis. Each such generic site has four different lengths to the square.

An off-axis site may hit both old values. Normalize its 2-center to 1. If its 4-center is i, the simultaneous intersections are −i and 2+i, and the latter is collinear with 1 and −i. Rotation and reflection cover every adjacent choice. If the 4-center is −1, the simultaneous intersections are (1±i√7)/2, with radius squared 2. Thus exactly one generic D4 orbit can have both old hits. This differs from the regular pentagon case. A point on an allowed diagonal can be written as (v,v) up to rotation. Its two seed lengths are 1+2v²±2v, each twice.

Every generic orbit is determined uniquely by its four distinct pinned numbers. In the fundamental sector x>y>0 the sorted values α<β<γ<δ satisfy

    α+δ = β+γ,        1 + ((δ−α)²+(γ−β)²)/16 = (α+δ)/2.

Indeed x=(δ−α)/4, y=(γ−β)/4 and the common mean is 1+x²+y². An axial pair α<β satisfies (β−α)²=4(α+β−2). An actual common midpoint determines at most one generic spectrum: among seven labels there are at most three distinct complementary pairs with that midpoint. Given R fixed by the midpoint, the sums of squares of any two of their distinct half-widths are distinct. Thus at most one pair of pairs can supply the required radius.

## A majority in one generic orbit

Suppose at least five of the eight sites in a generic D4 orbit are selected. Its complete orbital length palette occurs (for any group element g, the selected group elements A meet A g⁻¹). With R=x²+y², that palette consists of

    2R, 4R, 4x², 4y², 2(x+y)², 2(x−y)².

They are six distinct positive numbers for x>y>0 except at y=(√2−1)x, the regular-octagon direction. The two rotation distances cannot coincide with a reflection distance inside the open sector. Among the reflection distances, the two possible coincidences both give this stated ratio.

In the nonregular case at least one of the two old lengths 2,4 must equal one of these six, else there are eight. This gives three circles R=1/2,1,2 and eight straight lines, x or y in {√2/2,1}, or x+y or x−y in {1,√2}. The regular octagon gives one additional ray y=(√2−1)x. These twelve rational parameterizations over Q(√2) cover all candidates. A circle of radius r is parameterized by (r(1−t²)/(1+t²),2rt/(1+t²)); its missing point (−r,0) lies outside the generic sector.

The exact program majority_orbit.py forms the twelve squared lengths comprising the two seed numbers, four pinned numbers and six orbital numbers. All share a positive common denominator on each real branch. On each of the twelve parameterizations at least eight distinct numerator polynomials occur. An admissible t must identify some pair of the first eight, so its minimal polynomial over Q(√2) divides one of the 28 differences. For every irreducible factor the program counts distinct residues of all twelve numerators modulo that factor. This is the exact equality pattern at every root. It also discards identically vanishing denominators, incidences with a seed symmetry axis, and seed-pair collinearity. An irrelevant complex root or choice outside the fundamental sector would be retained, a safe enlargement. The output majority_orbit.json keeps only the unit circle, with factors t²±4t+1, t²−1/3 and t²−3. These are the parametrizations at non-square vertices of a regular dodecagon; equivalently R=1 already gives the necessary nine cocircular actual sites (the four seeds and five selected generic orbit members).

The independently investigated nine-cocircular theorem of research/cocircular_support therefore eliminates this majority case, as checked in nine_cocircular_review.md. One can separately use the punctured regular-dodecagon subcase of that theorem. The twelve-site square-orbit set has been used only to read lengths witnessed by selected points; an unselected orbit member is not assumed to have a known distance to an arbitrary later site.

A remaining candidate must have at least two generic types, each with at most four selected sites. If exactly two types occur, each has four selected sites and there are four axial extras, two on each admissible diagonal. Otherwise at least three distinct balanced four-label spectra on seven global squared labels must satisfy the radius constraints above. The complete computations for these two low-multiplicity alternatives are given in palette_enumeration.md.
