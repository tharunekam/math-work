# Two arithmetic progressions with a common midpoint and six distinct pinned lengths

Let a finite set of planar sites have at most eight positive distances, at most three sites on a line and at most four on a circle. Suppose it contains two distinct three-term arithmetic progressions with the same middle site and unequal step lengths. Write the five sites as (O,\pm u,\pm v), put \\( |u|^2=1,\ |v|^2=t<1\\), and select the sign of \\(v\\) so that \\(b=u\cdot v\ge0\\). The arms are independent, so \\(b^2<t\\).

Assume the six squared lengths \\(1,t,4,4t,1+t-2b,1+t+2b\\) are distinct. The set then has at most sixteen sites. The calculation is independent of the convex hull and of the multiplicity of every distance. It is an ordinary exact-computation proof for this subcase of Erdős 132.

## Radial measurements

Complete the palette to eight distinct positive real entries by adding arbitrary unused lengths if necessary. Let \\(e,f\\) denote its last two entries. Every site outside the five pins lies off both pin lines. For such a site \\(p\\), its squared norm \\(r\\) belongs to the palette. Its two unordered opposite pairs of squared spokes \\(A,B\\) and \\(C,D\\) satisfy

\\[
 A+B=2(r+1),\qquad C+D=2(r+t).
\\]

Both are affine-linear equations in \\(t,b,e,f\\). Given an unordered word, the absolute scalar products of \\(p\\) with the arms are \\(|A-B|/4\\) and \\(|C-D|/4\\). They cannot both vanish. If both are nonzero, the mixed term in the following equation distinguishes the two relative signs since \\(b>0\\). In every case a word supports at most two sites. For \\(x=p\cdot u, y=p\cdot v\\) the equation is

\\[
 (t-b^2)r=t x^2+y^2-2bxy .
\\]

The same formula on differences computes all pair distances. At least twelve sites outside the pins would be required for order seventeen. A radial circle supports at most four exterior sites, and a circle of squared radius \\(1\\) or \\(t\\) at most two.

## Proof by affine rank

The two sum equations have rank one or two on every admissible word. When all occupied words have rank one, there are 47 possible hyperplanes including both names of the two fresh palette entries. The intersection of all the hyperplanes containing a parameter tuple determines exactly which weak words are available. A closed enumeration of 7,061 admissible flats gives radial capacity strictly below twelve on all of them. This step uses only the two-sites-per-word bound and the radial circle capacities.

If there is an occupied word with two independent equations, take it first, up to swapping the two fresh labels. There are 2,329 possibilities, each giving an affine plane with two of the original variables as free coordinates. Every remaining sum equation on one arm becomes an affine line, an identity, or a nonzero constant on this plane.

* At a vertex of the line arrangement the coordinates are rational. Cramer's rule gives the exact tuple. The original signed norm and all site and pair tests use integer arithmetic. The replay considered 28,848,248 vertices across the charts. The shape and palette inequalities retained 2,001,800 of them, of which 51,457 passed a signed norm for the first word.
* On the complement of the vertices in a single line, use just the words whose two sums hold identically there. If their circular capacity can reach twelve, isolate all zeros of their nonzero signed norm polynomials. For sites whose signed norm holds identically, also isolate every eligible new pair distance that does not already hold identically. Every remaining parameter obeys the graph of persistent sites and edges. The 20,121 lines requiring this step produced 93,770 real root checks. None left a persistent twelve-clique, and no isolated root supplied one.
* In the open plane outside all sum lines, capacity can reach twelve in only fifteen charts. The same signed norm and pair-distance tests give a finite list of bivariate polynomials. Split their supports by polynomial gcd until generic feasibility on each component is constant. Relatively prime exceptional equations meet only over zeros of their two eliminants. The thirty-six checked components required no paired real-root instantiations and admitted no twelve-clique.

At each numerical palette the final graph uses the actual two signed Cartesian projections. Vertices on a pin line are discarded. Two vertices are joined precisely when their squared separation lies in the palette, with the same radial capacities during clique search. The full ordinary receipts are `generic-arrangement.json`, `generic-planes.json`, and `rank-one-sections.json`. The geometric identities are also stated in `../centered-rectangle/AntipodalFrame.lean`.
