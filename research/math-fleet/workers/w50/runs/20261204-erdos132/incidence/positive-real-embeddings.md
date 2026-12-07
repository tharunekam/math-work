# Real conjugate distance data for configurations with a frequent length

Let A be a finite set of distinct planar sites. Normalize its squared distances by any fixed positive nonzero scale, and let K be the subfield of the reals they generate. Let σ:K→ℝ be a field embedding such that every nonzero normalized squared distance has positive image. Suppose some actual length occurs on more than |A| unordered pairs. Then the conjugated data are again the squared distances of a Euclidean planar configuration. Distinct squared lengths and their multiplicities are preserved by the embedding. More strongly, a conjugated Heron determinant cannot be negative. If it were, every original length would occur on at most |A|−1 pairs and the original configuration would have at least |A|−1 rare lengths.

To obtain the dichotomy using only distance formulas, translate one site to the origin. Choose a first anchor b and let D be its squared norm. For any site v put X(v)=D+s(0,v)−s(b,v), where s denotes squared distance. Choose a noncollinear second anchor c and put

    H = 4D s(0,c)−X(c)²,
    Y(v) = 2D(s(0,c)+s(0,v)−s(c,v))−X(c)X(v).

In the original plane X(v)=2(b·v), H=4(b∧c)² and Y(v)=4(b∧c)(b∧v). The resulting distance identity

    4DH s(v,w)=H(X(v)−X(w))²+(Y(v)−Y(w))²

is a polynomial identity over the rationals. All normalizations by a common squared scale preserve it, and applying σ transports it to the conjugate data. Hereafter all the symbols in the identity denote their images. We have D>0 and H≠0 by the injectivity of σ and the original noncollinearity. If H>0 the points with coordinates X(v)/(2√D), Y(v)/(2√(DH)) give an explicit Euclidean realization. All conjugate nonzero distances are positive, so the new sites are distinct. In the collinear case, the one-dimensional coordinate X(v)/(2√D) suffices, since then 4D s(v,w)=(X(v)−X(w))² even before conjugation.

Suppose instead H<0. The two real null coordinates are f(v)=√(−H)X(v)+Y(v) and g(v)=√(−H)X(v)−Y(v). Their difference product satisfies

    (f(v)−f(w))(g(v)−g(w))=−4DH s(v,w)>0

for all distinct v,w. Hence f is injective and g increases strictly in the order given by f. Holding the left endpoint fixed, the displayed product strictly increases as the right endpoint moves right, because both factors are strictly increasing and positive. Every actual chord length can therefore appear at most once to the right of each site: equality of actual chord lengths implies equality of the conjugated squared lengths. Orienting each unordered edge to the right gives at most |A|−1 edges of each length. The distances from the least site to all other sites are pairwise distinct, giving at least |A|−1 rare lengths. This contradicts frequency and forces H>0. The result applies to any finite configuration having a positive real embedding of its squared-distance field.

With two terminal chains, the earlier circle calculation shows that a frequently realized terminal makes the squared terminal ratio x rational or a root of a nonzero quadratic polynomial over the rationals. In the irrational case the quadratic leading and constant coefficients are both negative in the one- and two-varying-chord formulas (if the constant vanished in the first formula, x would be rational). The product of the conjugate roots is positive, so the second root is positive. The three-varying-chord formula is linear. Therefore the nontrivial conjugate in the quadratic case preserves positivity of every normalized squared distance, and the configuration has a Euclidean Galois-conjugate realization as above.

This argument preserves equal true distances. It draws no conclusion that an arbitrary embedding preserves the given real ordering of K.
