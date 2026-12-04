# Seven Eisenstein sites need five distances

**Result.** Any seven sites in K=Q(√−3) with no three collinear determine at least five positive distances. This also proves the global half bound for twenty and twenty-one sites in K at the ramified prime.

## Extending five regular-hexagon vertices

In the basis (1,i√3), normalize the five sites to (2,0),(1,1),(−1,1),(−2,0),(−1,−1). Their squared lengths are {4,12,16}. If another site p gives total budget four, two of its five pinned lengths agree, so p belongs to one of six reflection axes of the complete hexagon. The origin is inadmissible because two opposite seed sites are present. At p away from the origin, each level circle meets the outer circle in at most two sites. Thus there are at least three distinct pinned lengths and at least two of them belong to the three old values.

For each possible axis direction d and signed parameter r, the squared length from rd to a seed v is 4+Q(d)r²−ru, where Q(x,y)=x²+3y² and u=2(d₁v₁+3d₂v₂). Two distinct old matches a,b on projections u,w force r=(a−b)/(w−u). Use representatives (1,0),(3,1),(1,1),(0,1),(−1,1),(−3,1) for the six axes. The program hexagon_five_extensions.py enumerates all old matches, tests the exact palette and all collinearities, and records the results in hexagon_five_extensions.json. Eighty distinct signed axis-radius choices give just two possible sites, (1,−1) or (−2,2). Both lie on the line containing the old site (−1,1). Thus a seven-site quadruple-distance set in general position cannot contain the five-site seed. The search applies to arbitrary real extensions of the normalized hexagon.

## Published seven-site classification

Lan and Wei explicitly define isomorphism to mean Euclidean similarity on printed p. 492. Their Theorem 8, printed pp. 504–507, classifies all 42 seven-point four-distance planar configurations. The following exclusions use the text's construction of each case rather than reading coordinates from a drawing. [Lan and Wei, *Mathematical Notes* 93 (2013), 510–522](https://doi.org/10.1134/S000143461303019X) · [Original Russian text, pp. 492–508](https://www.mathnet.ru/links/43fa109fbbd276ed862a3eeb4c0dcb0f/mzm10172.pdf)

| Cases | Primary source identification | Reason for exclusion |
|---|---|---|
| 701–703 and 708 | Theorem 8 on pp. 504–505 and 507 gives seven vertices of a regular nonagon. | Removing two vertices leaves three consecutive vertices. The ratio of the squared two-step chord to the squared one-step chord is 2+2cos(2π/9). The number α=2cos(2π/9) satisfies α³−3α+1=0, whose rational-root candidates ±1 both fail. Every squared-length ratio in K is rational. |
| 704 and 705 | Theorem 8, Situation I on p. 505, constructs both by extending a six-site diameter-vertex set with three distances. | Its five-site subsets have at most three distances. The four- and five-site K classifications in eisenstein-rigidity.md force a five-vertex regular-hexagon core, already excluded. |
| 706 | Theorem 8, Situation I, Case 1 on p. 505 identifies site 7 as the midpoint of sites 2 and 4. | These three sites are collinear. |
| 707 | Theorem 8, Situation I, Case 2 on p. 507 identifies the configuration as a regular octagon minus one vertex. | One of the two parity classes of octagon vertices is a full square, whose adjacent side ratio ±i lies outside K. |
| 709–742 | Theorem 8, Situation II, p. 507 constructs these 34 classes from five-site subsets with at most three distances. | The same five-site K classification and the hexagon extension test exclude them. |

For completeness, a seven-site K-configuration with fewer than four distances would already contain the congruence-scaled five-vertex hexagon by the five-site classification, and again be excluded by the extension result at budget four. This proves the seven-site assertion.

## Twenty and twenty-one sites

In a hypothetical twenty-site K-configuration with only nine global lengths, the prime over 3 separates three residue classes. Normalize by a smallest-valuation difference, take the largest class of size a≥7 and let E,O count its within-class and outgoing squared lengths. Their disjointness gives E+O≤9 and bisector counting gives (20−a)(a−O)≤aE. If a=7 this implies 13(E−2)≤7E, so E≤4, contradicting the seven-site result. If a=8 it would force 12(E−1)≤8E and E≤3, contrary to the known planar maximum of seven sites at three distances. If a=9 it forces 11E≤9E. If a≥10 the majority argument from global-distance-criteria.md applies using the known lower bounds for general-position subsets of sizes ≤15 and the verified K bounds through nineteen. Alternatively, use the same algebraic majority inequality O(20−a+2E)≥a(20−a) directly with the small-set cardinality bounds. Thus twenty K sites determine at least ten distances. Any twenty-one-site K set contains twenty sites, giving the same required bound ten.
