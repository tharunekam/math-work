# Distinct three-term progression differences on small integer sets

For a finite integer set A, let D(A) be the set of **positive** numbers d for which a,a+d,a+2d belong to A for some a. Write E₃(s)=max{|D(A)| : |A|=s}. The computations here establish E₃(7)=6, E₃(8)=8, E₃(9)=10, and E₃(10)=13. The two further transfers below establish E₃(11)=15 and E₃(12)=18. Finite computations and the mathematical exhaustion arguments below are the evidence. No Lean verification is claimed.

The minimum cardinality of an integer set with more distinct three-term differences than sites is **nine**. The minimum number of distinct directions for which independently translated three-term progressions can have union smaller than their number is **ten**. Indeed E₃(s)≤s for s≤8, using E₃(6)=4, E₃(5)=3, E₃(4)=2, E₃(3)=1 and E₃(s)=0 for s≤2. The same cone procedure computes these smaller values. With nine sites the displayed witness realizes ten directions. Arbitrary translation and dilation are allowed throughout. Independent progression starts need not be the multiples induced by a common integer offset.

| Sites | Maximum | Example |
|---|---:|---|
| 7 | 6 | 0, 1, 2, 4, 7, 8, 14 |
| 8 | 8 | 0, 2, 4, 8, 14, 15, 16, 28 |
| 9 | 10 | 0, 2, 4, 8, 9, 14, 15, 16, 28 |
| 10 | 13 | 0, 12, 17, 20, 22, 23, 24, 28, 34, 44 |
| 11 | 15 | 0, 10, 16, 20, 21, 22, 24, 27, 32, 44, 64 |
| 12 | 18 | 0, 24, 34, 40, 44, 45, 46, 48, 51, 56, 68, 88 |

## Exhaustion without a diameter cutoff

Translate the first site to zero and write the ordered points x_i as prefix sums of s−1 strictly positive gaps. A potential three-term progression i<j<k contributes a homogeneous equation h=2x_j−x_i−x_k=0. For every intersection L of these hyperplanes meeting the strictly positive orthant, enumerate C=L∩{g≥0}. A linear form vanishes throughout C exactly when it vanishes on every extreme ray. The strictly positive part contains a relative open subset of L, so C spans L.

Start with the coordinate rays of the orthant. At a cone C a new equation cuts a strictly positive smaller flat precisely when the equation takes both signs on the extreme rays. If a strictly positive point already lies on the new hyperplane, it can be perturbed slightly in either direction in L unless the equation vanishes on all of L. Conversely mix a strictly positive point of C with an opposite-sign ray (or start with the positive point on the hyperplane) to obtain a strictly positive point of the intersection.

For a crossing h, retain zero-valued rays and form h(u)v−h(v)u for every positive ray u and negative ray v. These generate C∩ker(h). To see this, write any point of the intersection as a nonnegative combination of the old rays and pair off its equal total positive and negative h-masses. This decomposes the point into those generators. Remove common factors from each generated integer vector. For an orthant intersected with a linear subspace, extreme rays are exactly the nonzero feasible vectors whose coordinate supports are inclusion-minimal, up to positive scaling. A vector with a larger support can be expressed using a smaller supported ray and a residual nonnegative vector. Two nonproportional vectors on the same minimal support can be combined by subtraction until a coordinate vanishes, contradicting minimality. Consequently it is safe to keep any one candidate per support before discarding proper supersets. If the dropped choice on a support differs projectively, that support was not minimal. Some smaller-support candidate exists in the generated list because all candidates are nonnegative.

At each feasible cone, record all triples whose h vanishes on every ray. For each such triple, evaluate its step x_j−x_i on all rays to obtain a vector. Its number of distinct step vectors is the directional score. Distinct vectors may coincide numerically at exceptional points, which can only reduce the count unless additional AP equations also appear. For an upper bound on any particular A, take the intersection determined by *every* AP equation holding on A: that flat is enumerated. Conversely each generic score is attained at a positive rational point by avoiding the finite family of additional AP and equal-step hyperplanes; scaling yields integers. No bound on the diameter is involved.

## Counting seven and eight sites

The positive cone search gives the following number of feasible flats, ordered by codimension.

- Seven sites: 1, 35, 420, 2,184, 4,463, 2,154 (9,257 total). Counts at scores zero through six are 1, 70, 950, 3,416, 3,714, 1,084, 22.
- Eight sites: 1, 56, 1,134, 10,918, 50,564, 96,440, 44,105 (203,218 total). Counts at scores zero through eight are 1, 126, 3,426, 27,750, 76,251, 73,804, 20,948, 894, 18.

An independent exact computation using rational row echelon forms for intersections and strict Fourier–Motzkin elimination for positivity reproduced every count at both sizes. It tested 46,272 distinct candidate spaces for seven sites and 1,568,050 for eight. Checked intermediate geometry integers had absolute value at most 210 and 930 respectively.

## Deletion and extension

Given m directions on an s-site set, choose one witnessing triple for each direction. Each survives deletion of s−3 sites, one at a time. The sum over all s single deletions of the number of surviving directions is at least (s−3)m. Whenever adding one site z increases the score, some AP through z uses two old sites a,b. Thus z is among (a+b)/2 and 2a−b for distinct ordered old sites. Doubling all old coordinates makes the complete candidate list integral.

A nine-site set with at least eleven directions must have an eight-site deletion of score eight, since 6·11>9·7. All eighteen eight-site maximal flats consist of one primitive positive gap ray. Their 796 candidate extensions have scores 8, 9, 10 respectively in counts 268, 484, 44. Extensions outside the candidate list add no direction, proving E₃(9)≤10.

To classify *all* nine-site maximizers, each must have an eight-site deletion of score at least seven, since 6·10>9·6. The 912 qualifying eight-site flats comprise 902 one-ray flats and 10 two-ray flats of dimension two. In a two-ray shape the old sites are linear forms in u,v>0, the ray coefficients. At a boundary point with a zero coefficient the remaining boundary ray has a zero gap: an extreme ray strictly inside the orthant cannot occur in a cone of dimension at least two. Each potential new site becomes a linear form in u,v after doubling the old points. Include every positive parameter ratio where an old AP equation vanishes without being identically zero, or two distinct possible new-site forms agree. These are all the parameter values where a new AP can appear. Site collisions or equalities of step lengths at other exceptional ratios can only lower the generic score. The sample (u,v)=(1,1+32M), where M is the maximum old site coordinate on either primitive ray, avoids all accidental equalities of sites, midpoint equations and signed steps: every coefficient in their linear comparisons has absolute value below 32M. Thus it realizes the generic step count. Across the ten shapes there are 178 exceptional positive ratios (counted for each shape separately), and no generic extension has score ten. The full extension census inspects 50,324 candidates and finds 210 occurrences of ten, giving precisely 32 normalized nine-site shapes up to positive dilation and translation. Reflections remain separately represented when they differ.

A ten-site set with fourteen or more directions has a nine-site deletion scoring ten since 7·14>10·9. The 32 nine-site maximal shapes have 1,678 extensions, scoring 10, 11, 12, 13 in counts 606, 966, 98, 8. No higher score occurs. Also 7·13>10·9, so *every* ten-site maximizer occurs here. There are two primitive ten-site shapes, exchanged by reflection. To bound eleven sites, 8·17>11·12 forces any potential score-17 example to extend one of these two ten-site maximizers. Among their 120 candidate extensions the greatest score is 15, excluding 17 and higher. Score 16 on eleven sites is decided by the second transfer below.

## Exact transfer to eleven sites

A possible eleven-site score of at least 16 would require a ten-site deletion of score at least 12, then a nine-site deletion of score at least 9, then an eight-site deletion of score at least 6. These implications use (s−3)m≤s times the best deletion score. The eight-site census at threshold 6 has 21,036 one-ray and 824 two-ray shapes and no higher-dimensional ones. At each extension the requested score is strictly above the preceding size's global maximum, so the added point necessarily belongs to a three-term progression with two old points. Enumerate the same midpoint and extrapolation forms as before.

For every two-parameter shape retain the coordinate forms rather than a single sample whenever its generic extension meets the requested score. Test every positive ratio at which a three-point midpoint equation not identically zero becomes true, allowing all three choices of midpoint because point order can vary. At any other parameter, point coincidences and equal step sizes can only decrease the generic score. The sample (1,1+16M), with M the greatest absolute coefficient among the extended site forms, avoids all accidental site, AP and step equalities. Column translations, positive column scaling, swapping columns and permuting the sites preserve the represented family and allow deduplication. All sites in a scalar representative are normalized by translation and their gcd.

The nine-site stage is covered by 1,406 scalar shapes and six two-parameter families. The ten-site stage yields 86 scalar shapes and no surviving generic family. Their 5,674 extensions have at most 15 steps. Together with the explicit eleven-site witness this gives E₃(11)=15. The verification program is `ap3_transfer.js`, and its JSON output is `ap3_transfer_receipt.json`.

## Actual integer multiples

For each of the 32 primitive nine-site maximizers, the receipt lists a pair of step sizes d,e, their gcd q, and the residues modulo q of every allowable triple start in each row. The two lists are disjoint in every case. To realize both triples as multiples after shifting the entire shape by X would require their starts to coincide modulo q. Thus none of the 32 realizes all ten directions by actual divisibility. This obstruction survives every translation and positive dilation: the normalized shape has gcd of all differences one, so an integer realization is c+λA with a positive integer λ, and divisibility of any selected point by its step λd forces λ to divide c. Dividing by λ would then give simultaneous congruences on the primitive shape, already excluded.

The matching guarantee is sharp for independently selected triples of actual multiples. The ten sites {112,120,126,128,129,130,132,135,140,144} accommodate eleven rows of three consecutive multiples. Examples (step, first multiple) are (1,128),(2,126),(3,126),(5,130),(6,120),(8,112),(9,126),(10,120),(12,120),(14,112),(16,112). The companion transfer program directly checks every term and divisibility assertion.

Consequently any collection of at most ten distinct positive integer moduli, with any three consecutive multiples selected for each modulus independently, admits distinct representatives. For every subfamily of at most nine rows the ordinary E₃ bounds rule out a deficient union. A deficient ten-row subfamily must have a nine-site union attaining E₃(9)=10, excluded by the congruence obstruction above. Apply Hall's theorem. In a common interval of length at least 3n, each modulus at most n has at least three consecutive multiples. An independent size check on all 32 shapes also gives min(d)/max(d)≤1/7 for their ten directions, forcing at least 21 hits of the shortest row in any interval of length 3n.

## Eleven rows in a common interval

Let I contain H consecutive integers, let H≥3n, and take any family of distinct positive moduli at most n. Every subfamily of at most eleven rows of multiples in I has a system of distinct representatives. Equivalently, any Hall-deficient subfamily in this interval setting contains at least twelve rows.

It suffices to exclude eleven directions with at most ten occupied sites, since the previous section covers subfamilies of size at most ten. Each row contains at least three consecutive multiples. Nine sites support at most ten distinct directions, so the union must have exactly ten sites. Let q be the largest of the eleven directions. Any selected modulus d has at least floor(H/d) multiples in I. Thus 11d>H≥3n≥3q is necessary for deficiency. All eleven directions would have to lie in the same band (3q/11,q].

We classify all ten-site sets of score at least eleven before counting their directions in this band. Choosing one triple per direction and deleting a single site shows that each such set has a nine-site deletion of score at least eight, since 7·11>10·7. In turn some eight-site deletion has score at least six by 6·8>9·5. Start with the 21,036 scalar and 824 two-parameter eight-site shapes at this last threshold. Active extensions, in which the extra site belongs to an AP, give 33,476 scalar and 1,190 two-parameter shapes at size nine. Their active ten-site extensions give 3,206 scalar and 26 two-parameter shapes of score at least eleven.

One additional case occurs at size nine. If the new point belongs to no AP, the eight-site parent already scores eight and must be one of the eighteen scalar maximizers. An arbitrary extra coordinate is covered by assigning the old points the vector coordinates (x,0) and the new point (0,±1), with positive coefficients u,v shared by all points. Because the parent includes zero, a fresh point never has coordinate zero after translation. All extensions of these 36 extra nine-site families are included. They produce 1,486 scalar ten-site shapes already in the earlier list and no qualifying generic families. At the ten-site step the old set has at most ten directions, so the new point must belong to an AP.

For each scalar set, and each q among its actual positive AP steps, count the steps d≤q with 11d>3q. The maximum is ten. For each two-parameter family, inspect every positive rational ratio u/v at which sites can collide, a midpoint equation can change, two absolute site differences can change order, or an equality 11|a|=3|b| can hold between two site differences. The points recorded are all finite roots of the corresponding nonzero homogeneous linear forms, including both possible signs. On each complementary open interval all the data needed for the count are constant. Between consecutive wall ratios take their mediant, also using 0/1 and 1/0 as the outer endpoints. Across the 26 families, 6,254 point and open-interval representatives give a maximum of nine. Thus no ten-site support can contain eleven directions in the required band. This bound also holds for independently phased residue classes inside the common interval. Up to nine rows the free-progression bounds suffice. For ten rows, the ten directions on each of the 32 possible nine-site supports have smallest step at most one seventh of the largest, forcing at least 21 hits of that row. The eleven-row argument uses only the number of interval hits and the band restriction.

Run `node ap3_interval.js` to reproduce `ap3_interval_receipt.json`. The receipt records both extension passes, the histogram of scalar maxima, and the parametric maximum.

## Twelve sites and a first interval for thirteen

A twelve-site set with at least eighteen directions must have an eleven-site deletion scoring at least fourteen by 9·18>12·13. An eleven-site set with at least fourteen in turn has a ten-site deletion scoring at least eleven by 8·14>11·10. Start with the complete 3,206 scalar shapes and 26 two-parameter families at size ten from the interval computation. Their eleven-site extensions at threshold fourteen give 312 scalar shapes and no generic family. The 24,990 candidate extensions of the 312 reach at most eighteen. The two twelve-site maximizers are reflections up to translation, both recorded with full directions in the interval receipt. This proves E₃(12)=18.

If a thirteen-site set reaches 23, then 10·23>13·17 forces a twelve-site deletion scoring eighteen. The 168 candidate extensions of the two twelve-site maximizers have at most twenty directions. One of those extensions realizes twenty, giving 20≤E₃(13)≤22.

## Replay

Run `node ap3_support.js` in this directory. Its JSON output is recorded in `ap3_support_receipt.json`. Run `node ap3_rref.js` for the separate rowspace/strict Fourier–Motzkin replay. Its output is recorded in `ap3_rref_receipt.json`. The classifier, extension transfer and witness check use only JavaScript's standard integer operations with checked arithmetic on geometric quantities. Set keys encode complete rays or directions; hashing is not used as an equality surrogate.

The finite extremal function here is the distinct-difference quantity in Erdős problem 1097. Its inverse appears in Green and Ruzsa's formulation F′₃(N) of the arithmetic Kakeya problem. These finite counts supply unrestricted small-family information for the progression-expansion child of Erdős 711. The statement about all integer rows at all large cutoffs remains open.

- Erdős problem 1097: https://www.erdosproblems.com/1097
- B. Green and I. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*. https://doi.org/10.1007/s10998-018-0270-z
