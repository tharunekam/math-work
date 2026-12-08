# Equality in the sparse-half bound for the reflection-invariant Grötzsch graph

Let $G$ be the Mycielski graph of $C_5$. Give its vertices nonnegative real weights $p$ of total one, invariant under a reflection of the original pentagon acting on its five shadows. Assume $\alpha(p)\le 2/5$, where $\alpha$ denotes the greatest mass of an independent set. For $0\le h\le p$ of total weight $1/2$, count both orders of each edge in $Q(h)$.

**The minimum of $Q(h)$ equals $1/25$ exactly when the induced graph on the positive-weight vertices is a complete blow-up of $C_5$ with mass $1/5$ in each of the five vertex classes.** Every other such weighting admits a half with $Q(h)<1/25$. In particular the inequality is strict whenever $\alpha(p)<2/5$ or all eleven vertex weights are positive. In the fixed six-dimensional orbit-mass coordinates, the equality set is a finite union of points and closed line segments.

The primary certificate is `966ec6d223a969e9d941e9232535dccb730faa03`. The strict face audit `038fdde2c9f2f4d22a554ceeab0d6329434660b5` showed that its interpolation can reach the bound only on faces with at most four corners. This supplement checks the equality locus and gives an explicit extension to asymmetric weights.

## Why the certificate gives both implications

On each primary terminal simplex, use the feasible endpoint halves $h_i$ and their checked gaps $g_{ij}=1/25-B(h_i,h_j)\ge0$, with $B$ the ordered bilinear edge form. At barycentric weights $a_i$, interpolation gives a feasible half of energy $1/25-\sum_{ij}a_i a_j g_{ij}$. Consequently if the minimum equals $1/25$, every pair of active corners, including the loops, has gap zero. The independent verifier traverses all 114,965 primary leaves and recovers the set of maximal such corner subsets. After identifying equal geometric faces there are exactly 1,017, on 469 original points.

The smaller certificate covers all 1,017 faces by 1,050 simplices. It specifies 33 further exact midpoint splits and 577 integral endpoint half-vectors. The independent verifier reconstructs every split, verifies every capacity, half mass and ordered polarized inequality, and enumerates every maximal zero-gap corner set in the new pieces. There are 166 occurrences on just eight distinct orbit-mass points, with at most two corners per occurrence. For each occurrence, it takes the union of the corner supports and groups its vertices by equal open neighborhoods. It checks every adjacency between and within classes, verifies the quotient is a five-cycle, and confirms that every corner puts weight $1/5$ on each class. These equalities hold under convex combinations. Removing vertices of zero resulting weight preserves the complete blow-up and the same five positive class totals. This proves necessity. The verified numbers and all eight endpoint vectors appear in `receipt.json`.

For sufficiency, on a complete blow-up all ordered energy depends only on the five class masses of a half. Every feasible five-cycle half lifts by distributing its selection in each class proportionately to the vertex weights. On the uniform five-cycle a minimum occurs at an extreme half. Holding all other coordinates fixed while moving mass between two nonsaturated coordinates gives an affine or concave quadratic in the amount moved, so an endpoint has energy no larger. At an extreme half two classes carry $1/5$ each and a third carries $1/10$. If the full classes are adjacent their mutual edge already contributes $2/25$. Otherwise the third class touches at least one of them, giving at least $1/25$. Filling classes 0 and 2 and taking half of class 3 attains the bound.

The neighborhoods in a five-cycle are independent pairs of classes. Hence every extremal weighting has $\alpha(p)=2/5$. Every final zero-gap corner set omits a vertex, as the verifier also checks directly. All five pentagon reflections follow by conjugating the chosen reflection by a rotation of the graph.

## An explicit asymmetric sufficient condition

Suppose $\alpha(p)\le 2/5-\varepsilon$ with $\varepsilon>0$. Write

$$\eta=5\varepsilon/16,\qquad \gamma=\eta^2/1800,\qquad
\tau=\min\{1/7,\varepsilon/14,5\gamma/56\},\qquad
m=\min\{(3/204800)\tau^2,\gamma/2\}.$$

Then $p$ admits a half of energy at most $1/25-m$. Every normalized, possibly asymmetric $w$ with $\alpha(w)\le2/5$ and total-variation distance $D(w,p)\le5m/4$ has a sparse half of energy at most $1/25$.

To see the margin, take an original terminal simplex containing $p$. Consider the corners whose barycentric coefficients are at least $\tau$. If two such corners (possibly equal) have a positive gap, their contribution to the interpolated margin is at least $(3/204800)\tau^2$, by the first audit. Otherwise they belong to an originally tight face. Renormalize their coefficients to a distribution $q$ on this face. The total discarded coefficient is less than $7\tau$, so $D(p,q)<7\tau$ and $\alpha(q)\le\alpha(p)+D(p,q)<2/5-\varepsilon/2$. The choice $\tau\le1/7$ ensures at least one coefficient is retained.

Choose a refined simplex containing $q$. It has at most four corners. If every pair with coefficients at least $\eta$ had gap zero, the corresponding corners would share a saturated independent set by the verifier. Its mass at $q$ would be at least $(2/5)(1-4\eta)=2/5-\varepsilon/2$, a contradiction. The retained set is nonempty since $\eta\le1/8$. The least positive refined polarized gap is exactly $1/1800$, hence $q$ admits a half of energy at most $1/25-\gamma$. Transferring it back to $p$ costs at most $(4/5)D(p,q)<(28/5)\tau\le\gamma/2$, by the total-variation argument in the preceding stability certificate. Applying the same transfer from $p$ to $w$ proves the claim. For a given $w$, averaging it with its reflected image gives one canonical choice of $p$.

## Reproduction

The independent verifier uses Python's standard library. The primary packet and this supplement together provide all input.

```sh
primary=../grotzsch-reflection/certificate.json.xz
python3 verify_equality.py "$primary" equality.json.zlib > replay.json
cmp replay.json receipt.json
python3 verify_equality.py --faces "$primary" > faces.json
python3 generate_equality.py faces.json regenerated.json.zlib
cmp regenerated.json.zlib equality.json.zlib
```

The supplement has 11,107 bytes and SHA-256 `e65479a6dbafc435df27ee926753ab66b19e90ec4ac9b9fe01cdfea82ed44dfd`. The native Lean run `47987388959` checks the underlying non-strict reflection bound. These additional strictness, equality and asymmetric-transfer results have exact integer and rational verification plus the argument above. The registered 16-vertex heavy-core theorem remains open. The independent 991-root ten-class native aggregate is run `47988183201`.
