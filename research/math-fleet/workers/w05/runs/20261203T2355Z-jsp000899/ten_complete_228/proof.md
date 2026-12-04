# The complete ten-site, at-most-six-distance equality catalogue

**Result.** The supplied catalogue has 228 inequivalent equality patterns of ten planar sites with at most six distinct positive distances. Every one has a real Euclidean realization. This matches the 228-candidate upper bound in Table 9 of Szöllősi and Östergård. All possible no-three-collinear realizations are incompatible with membership in a 16-point set with at most seven distinct distances, by the pattern-specific obstructions below. This last conclusion concerns all assignments of lengths respecting a pattern, including assignments geometrically different from its catalogue witness.

A pattern records only which edges of the complete graph on ten sites have equal length. Relabeling the sites or all of the colors does not change the pattern. The entries in `catalog.json` list the colors for edges $(0,1),(0,2),\ldots,(0,9),(1,2),\ldots,(8,9)$. A zero digit is a color. The diagonal is omitted. Squared distances throughout give the same equality patterns as positive Euclidean distances.

## Completeness

Szöllősi and Östergård enumerate candidate Gram matrices up to site and color permutations. Their Table 9 gives 228 candidates at order ten for at most six planar distances. A true real Euclidean configuration always passes their tests: its twice-Gram matrix about any selected origin has rank at most two, and one squared distance can be rescaled to one while all others stay distinct and nonzero. The restriction of the configuration to any subset also has this property. Equivalently the nonzero discriminant in Proposition 12 admits the inverse required by equation (5). Only the published upper bound is invoked here; no assumption that each candidate was originally checked for positive semidefiniteness is needed. [Szöllősi and Östergård, Proposition 12 and Table 9](https://doi.org/10.37236/8565)

The first 226 source witnesses comprise 199 triangular-lattice sets, 22 circle or circle-plus-center sets, four pairs of concentric regular pentagons, and one Harborth configuration with two added sites. `verify.py` checks each one independently. The lattice case uses the exact integral form $x^2+xy+y^2$. Circle points are represented by roots of unity in the relevant cyclotomic field with conjugation by inversion, including any center separately. Distances in the two pentagons are computed in an algebraic number field containing their given radii and $\sqrt5$; the inner and outer cosine formulas give every one of the 45 lengths. The Harborth calculation is Cartesian over $\mathbb Q(\sqrt3)$. Each shape has ten distinct points and at most six lengths. Whenever an explicit source matrix is supplied, its equality partition must agree with the independently computed metric partition.

The last two rows have simple Cartesian witnesses over $\mathbb Q(\sqrt3)$; the full coordinates are in `new_patterns.json`. Both use the same positive, distinct squared lengths, in the order of the labels in the corresponding word:

$$3,\quad 4-\sqrt3,\quad 2+\sqrt3,\quad 2-\sqrt3,\quad 2,\quad 1.$$

For a compact reconstruction, put $d_{ij}$ equal to the value of the color of edge $ij$, and $d_{ii}=0$. The points $P_0=(0,0)$, $P_2=(1,0)$ and $P_1=(1-\sqrt3/2,1/2)$ are common to both realizations. The rest are given by

$$x_i=(1+d_{0i}-d_{2i})/2,\qquad y_i=d_{01}+d_{0i}-d_{1i}-2x_1x_i.$$

The program checks directly that $(x_i-x_j)^2+(y_i-y_j)^2=d_{ij}$ on all 45 pairs of each matrix. This exact substitution is an admission certificate independent of how the words were found. The canonical words are

```
355335555555544332452545545254335415314402203
355354535555354532445555552244425315213203304
```

`equivalence.py` constructs a canonical word for each matrix. It groups colors by their sorted vertex-degree profiles and tries all orderings within each tied group. For a fixed ordered palette, it chooses vertices by their degree vectors and colors to the already chosen vertices, branching on every tie. An isomorphism preserves the candidate choices at each step, so the minimum word among the resulting leaves is an invariant. Conversely equal words provide an explicit vertex and color correspondence. The verifier obtains 228 different canonical words. A separate vertex-edge-color incidence refinement invariant also gives 228 distinct digests. Thus there are at least 228 genuinely realizable inequivalent candidates. The published upper bound proves equality and completeness.

## Geometric consequences of the equality patterns

Of the 199 lattice rows, 189 already contain three distinct apices equally distant from the two endpoints of a common base. They must be collinear on the perpendicular bisector in every possible real realization. The remaining ten are independently ruled out in general position by exact Gram ideals using free color lengths and invertible area for a selected triple. The 22 circular rows have at least nine circle vertices in every general-position realization, by extension of partial cyclic shifts to plane isometries. The four double-pentagon patterns carry a full regular pentagon, and the Harborth row carries a full square, independently of actual color values. These cases are excluded by the respective nine-circle, pentagon and square results. Witnesses and a second independent set of Gram equations are recorded in `../ten_cores_audit/review.md`.

The two new words are excluded even without any of these other theorems. In the first, each of vertices $1,6,9$ is equidistant from vertices $3$ and $5$. In the second, each of vertices $0,4,6$ is equidistant from vertices $3$ and $7$. The three apices of each base are collinear in every real realization, regardless of the numerical squared lengths.

It follows that a 16-site general-position set with at most seven distances could have no ten-site subset with at most six. In particular, if one distance were covered by at most six vertices, deleting those vertices would give such a subset. The separate diameter argument in `../diameter_ten_core/reduction.md` supplies a cover of size at most six for the diameter, leading to the desired contradiction at 16 sites. A 17-site set with at most seven distances would contain a forbidden 16-site subset. This argument establishes the conjectured bound at those two sizes and does not address every larger cardinality.

## Reproducing the discovery

`discovery_replay.py` reproduces the finite-field search that identified the last two words. For each $p=23,37$ it tries $x^2+\delta y^2$ with $\delta=1$ and a nonsquare, and all six-value subsets of $\mathbb F_p^*$ containing 1. A pair of sites at normalized squared distance 1 can be placed at $(0,0),(1,0)$; the orthogonal complementary coordinate has one of the two square classes. The other sites must have both anchor distances among the six labels. A graph on these sites joins pairs whose mutual norm belongs to the same six values. Exhausting cliques yields the candidate equality matrices. An independent C++ implementation canonicalizes all outputs. The only order-ten canonical words seen in both runs and absent from the initial 226 are the two printed above. The primes also split $\sqrt3$, as expected from the exact real solutions. The modular computations discover words; the exact coordinates and the published universal upper bound certify the catalogue.

From this directory run `python verify.py` and `python discovery_replay.py`. These scripts write or compare the compact catalogue and coordinate witnesses and report the per-prime counts. The package contains its original 226 input rows. The general-position obstruction notes named above are separate dependencies for the final geometric application.
