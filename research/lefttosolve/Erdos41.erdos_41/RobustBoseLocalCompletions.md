# All local completions of a robustly saturated cubic Bose row

Let q be a sufficiently large odd prime power, v=q³−1, and B the cubic Bose–Chowla chart in Z/vZ. There is an ordinary q-site B₃ row L⊂[0,2v) with one representative of each chart residue and the following property, with an absolute constant η>0. Take any T⊆L obtained by deleting at most ηq sites. Then **all** ordinary B₃ sets S with T⊆S⊆[0,2v) are described by these two conditions:

1. Every site of S reduces to B modulo v.
2. At most one residue occurs twice in S.

Conversely every such S containing T is B₃. Hence all maximal extensions in this window have exactly q+1 sites: both lifts of one residue and one lift of every other residue. Even the one-site admissible positions are exactly the full inverse image of B in the window. The same classification holds for translated windows/rows; affine unit changes of the chart residues also preserve the construction. This is a local completion theorem for a family of ordinary integer rows.

## Five distinct old sites at every exterior residue

Write B={log_g(θ+a):a∈F_q}, with θ of degree three, g primitive. The chart is modular B₃ by the equal-monic-cubics argument. Its q sites lie in distinct cosets of the scalar subgroup H (the logarithms of F_q^*), since proportional monic linear factors at θ must coincide. We use the finite-field pencil already established in [BoseFourDifferenceIntervals.md](BoseFourDifferenceIntervals.md): if d∉H∪(B−B), the equation

    c+d'−e−f = d    (mod v)

has ≥q/8 witnesses on four distinct chart sites for q sufficiently large. In this family each site occurs in at most two witnesses. The pencil intersects the affine planes of monic quadratics and tests their two discriminants by the quadratic-character bound. No assertion about new ordinary lifts follows from the pencil by itself.

Fix x∉B modulo v. At most one b∈B has x−b∈H. At most two have x−b∈B−B. Indeed x=b+a−c would be a proper two-plus/one-minus representation since x∉B. Any other such representation has the same negative site and same unordered positive pair: cross addition gives equal triple multisets and the negative site lies outside its positive pair. Its first positive entry b has only two choices. This leaves at least q−3 possible anchors b. For each, the pencil supplies ≥q/8 four-site witnesses, at most two using b. In particular there are ≫q² five-site representations modulo v.

There is also a matching of floor(q/100) five-site representations of every exterior residue x. Given k previous disjoint rows, choose a generic b outside their 5k sites. Avoid b and all used sites in its four-site pencil: these exclusions destroy at most 2(5k+1) witnesses. This is below q/8 at every stage k<q/100 for q sufficiently large. Each chosen row gives five distinct sites, disjoint from all earlier rows, with x=b+c+d'−e−f.

## One simultaneous ordinary lift with deletion tolerance

Independently at each chart site, use its representative in [0,v) or that representative plus v, with probability 1/2 each. This is always an ordinary B₃ row since the residues are modular B₃. Fix an integer x∈[0,2v) with non-chart residue. For any of its five-site witnesses the unlifted value w lies in (−2v,3v). Thus (x−w)/v is one of −2,−1,0,1,2,3. Three positive and two negative lift bits attain every one of these corrections. A given witness realizes x as an **ordinary integer** with probability at least 1/32. Witnesses in its matching use disjoint bits. A binomial lower-tail bound gives probability exp(−Ω(q)) that fewer than q/10000 work. A union bound over <2q³ possible x proves the existence of a single lift in which they all have that many disjoint proper witnesses. For example take η=1/20000. With at most ηq sites lost, some witness still gives x+e+f=b+c+d'. Adding x would violate B₃. The witnesses cover every exterior integer regardless of which sites get deleted afterward.

For the converse, reduce any ordinary triple collision modulo v. The two multisets of residues must agree. If one residue has two lifts, all contributions from other residues are fixed; the number of upper lifts at that residue is determined by the ordinary total. This proves uniqueness of the entire triple. If two residues r,s were each doubled, then r+(s+v)=(r+v)+s contradicts B₂, a consequence of B₃ by padding. These arguments prove the exact completion and size statements.

## A conditional consequence for an infinite row

Katz's line-character bound gives |Σ_{b∈B} exp(2πitb/v)|≤2√q for every nonzero t modulo v. Translations, reflections and multiplication by a unit preserve the bound. For any cyclic interval I of length h≤v/10,

    |I∩B| ≪ qh/v + √q.

For clarity, let J be a cyclic interval of 2h consecutive residues. A translate of |J∩(J+u)|/h majorizes 1_I. Before translation its Fourier coefficients are nonnegative, their sum in the normalized expansion is 2, and its constant coefficient is 4h/v. Translation leaves their absolute values unchanged. Pairing with the chart gives the display without a logarithm. The character bound is [Katz, An estimate for character sums, Theorem 1](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf).

Suppose an ordinary infinite B₃ set A contains η-close retained donors from such saturated constructions inside unbounded initial windows [0,2v), with any admissible chart rotations and units. At X=floor(q^(5/2)), its prefix has at most O(√q) sites, by the exact completion classification. Consequently |A∩[1,X]|/X^(1/3)≪q^(−1/3) along those windows. This proves the Erdős conclusion under the stated occurrence hypothesis. No result here forces such occurrences in an arbitrary infinite row. Uniform interval counting also applies to short subintervals of arbitrarily translated saturated windows.

## Finite verification

The replay [check_bose_local_completions.js](check_bose_local_completions.js) uses the archived finite-field constructor and enumerates every support with five different sites and every assignment of two negative signs. For fixed 31-, 43- and 59-site ordinary lifts every exterior target in the entire window had a proper witness. For q=59 all 410638 exterior targets had at least four pairwise site-disjoint witnesses and at least 32 witnesses before matching. This certifies the entire classification after any three site deletions in that explicit 59-site example. Every possible singly doubled full chart was separately checked by ordinary triple enumeration. The all-q proof uses the character estimates and probability argument above rather than extrapolation from these rows.
