# The deletion cost of a third independent blow-up layer

Hefty, Horn, King and Pfender overlay two independent blow-ups of random template graphs. After deleting a vanishing fraction of edges, they obtain their triangle-free lower-bound construction for R(3,k). Their parameters are m=n/log²n and p=β√(log n/n), with β=1/2. Section 2 also mentions choosing deterministic algebraic or geometric projections. [HHKP, §2, arXiv:2510.19718v3](https://arxiv.org/html/2510.19718v3#S2)

Consider the same construction with three independent templates of the same density. With probability tending to one, its largest triangle-free subgraph retains (2/3+o(1)) of its edges. The obstruction already appears among the triangles whose three edges have distinct template colors. The following argument also allows unequal densities and deterministic projection maps.

## A finite variance estimate

Fix maps πᵢ from a common n-vertex set to template sets of size mᵢ, i∈{1,2,3}. Independently sample Gᵢ∼G(mᵢ,pᵢ). The colored host contains an i-edge on uv if πᵢ(u)πᵢ(v) is a template edge. Keep colors as distinct copies when several occur on a pair. Let sᵢ be the largest fibre of πᵢ and tⱼₗ the largest intersection of a j-fibre with an l-fibre. Suppose, as n→∞, that

    sᵢ = o(n pᵢ) for every i,
    tⱼₗ = o(n pⱼ pₗ) for every j≠l.

For distinct u,v and distinct j,l, let W count x∉{u,v} for which ux is a j-edge and xv is an l-edge. A witness x is eligible if its j-coordinate differs from u's and its l-coordinate differs from v's. There are n−O(sⱼ+sₗ+2) eligible vertices, so E W=(1+o(1))n pⱼ pₗ, uniformly in u,v. The finite bound is

    Var W ≤ n tⱼₗ pⱼ pₗ + n sⱼ pⱼ pₗ² + n sₗ pⱼ² pₗ.

Expand the variance as the sum of covariances over ordered pairs of eligible witnesses. If both witness coordinates agree, the joint probability is pⱼ pₗ. There are at most n tⱼₗ such ordered pairs, including the diagonal. If only the j-coordinate agrees, the joint probability is pⱼ pₗ² and there are at most n sⱼ such pairs. The l-coordinate case is symmetric. With neither coordinate equal the two indicators are independent, because in each template their star edges have a common center but distinct leaves. Dividing by (n pⱼ pₗ)² and using the hypotheses gives a uniform relative variance o(1).

## A sharp transversal for rainbow triangles

Let Aᵢ=binom(n,2)pᵢ and μᵢ=2n pⱼ pₗ, where {i,j,l} is the three-color set. For an available i-edge e let Lₑ count its rainbow triangle incidences, distinguishing every assignment of colors to the three sides. This load is the sum of W for the two orientations of e. Its values are independent of the event that e is an i-edge. The mean estimate, Cauchy–Schwarz and the variance estimate give

    E |Lₑ−μᵢ| = o(μᵢ)

uniformly over possible endpoint pairs. Markov's inequality yields, simultaneously for all three layers, a total absolute load deviation o(Aᵢ μᵢ) over the occupied i-edges, with probability tending to one.

The number of i-edges is (1+o(1))Aᵢ. Indeed, it is a sum of independent template-edge Bernoulli variables with weights equal to the product of the two fibre sizes. The sum of weights is binom(n,2)−O(nsᵢ) and the largest weight is at most sᵢ². The variance is at most pᵢ sᵢ² n²/2=o(Aᵢ²). Every rainbow incidence has exactly one i-edge. Thus its total count T is (1+o(1))B, where the same number B=Aᵢ μᵢ applies to every color.

Take any colored-edge deletion set which hits all rainbow triangles, and let Fᵢ be the number of deleted i-edges. Count the rainbow triangles through the deleted edges. Counting several times only increases the resulting bound. The deviation estimate is uniform in the deletion set because it sums the errors over *all* edges. It gives

    T ≤ ∑ᵢ μᵢ Fᵢ + o(B),
    ∑ᵢ Fᵢ/Aᵢ ≥ 1−o(1).

Consequently every rainbow transversal costs at least (1−o(1))min Aᵢ. Deleting the entire smallest color layer meets every rainbow triangle and gives the matching upper bound. For the simple host, assume max pᵢ=o(1). The expected fraction of each color layer occurring on multiply colored pairs is O(max pᵢ). Discarding these pairs changes the normalized deletion sum by o(1) with high probability. Each remaining deleted simple edge has just one color, proving the same lower bound for simple-edge deletion.

## The equal-density triangle-free optimum

For HHKP's m and p, independent uniform triple labels give sᵢ≤2log²n with high probability by a binomial tail bound and a union bound over m cells. Also tⱼₗ≤2 with high probability, since the chance that some three vertices agree in a given two coordinates is at most binom(n,3)/m⁴=o(1). Conditioning on injective triples preserves these estimates, since the unconditioned probability of any triple-label collision is O(n²/m³)=o(1). More generally, any prescribed design satisfying the two fibre bounds above has the same rainbow obstruction. At these parameters tⱼₗ=o(log n) suffices, so a design in which each two-coordinate projection is injective also works if its marginal fibres obey the stated bound.

After deleting one complete layer, one can eliminate all remaining triangles at a further cost o(n²p). For a monochromatic triangle, delete every base edge that participates in any template triangle. A fixed base edge, conditioned on its presence, faces probability at most mp²=o(1) of this occurrence. For a mixed triangle with a double j-color and a single i-color, remove every i-edge whose two endpoints have equal j-labels or whose two j-labels have a common neighbor in the j-template. The equal-label condition accounts in expectation for at most O(p n sⱼ) such edges. Distinct j-labels have probability at most mp² of a common neighbor, independently of the i-edge event. All these expected losses are o(n²p), so Markov's inequality gives the desired alteration. This also works for fixed designs at these parameters.

Thus in three equal layers the minimum triangle-removal cost is (1/3+o(1)) of the entire host, and the maximum triangle-free edge count is (2+o(1))binom(n,2)p. Adding a third independent low-overlap layer cannot raise the leading obtainable edge density over two by making a small alteration. The independence number of a selected subgraph remains a separate issue. In particular this result does not determine R(3,k). Dependent templates or coordinate overlaps large enough to violate the variance bounds fall outside the calculation.

## Predetermining which colors a host pair may receive

There is a separate deterministic restriction on choosing the color supports in advance. On each pair uv assign three weights in [0,1], one per color. On one triple let M be the 3×3 matrix of weights, with rows indexing sides and columns indexing colors. Its permanent is the sum of the six products of weights over rainbow assignments. Then

    2 ∑ᵢⱼ Mᵢⱼ ≤ 12 + per(M).

Indeed, any x,y,z in [0,1] satisfy x+y+z≤2+xyz. Apply this inequality to each assignment and sum. Every entry occurs twice. Summing over all unordered vertex triples, for n≥3 the total palette weight S and total rainbow assignment weight T obey

    S ≤ 2 binom(n,2) + T / [2(n−2)].

In particular a design excluding every rainbow triangle in advance has at most two full layers of allowed edge positions, even if the host pairs are assigned different palettes. Allowing a fixed positive fraction of host positions beyond two full layers creates Ω(n³) total rainbow-assignment weight. Both the envelope at T=0 and the coefficient of T are sharp, as seen by allowing the same two colors everywhere, and by allowing all three everywhere, respectively.

## Reproduction

FixedDesign.lean checks the full finite covariance-sum bound for arbitrary coordinate maps and all three fibre caps using the exact Bernoulli star moments. Palette.lean checks the nine-variable fractional palette inequality. Rainbow.lean checks the deterministic uniform cover inequality on finite sets, the relative-variance algebra, and the conversion from a weighted incidence bound to normalized deletion fractions. The random-template analysis and construction of the matching alteration are the written proof above. Run `python3 rainbow_audit.py` to enumerate exact fixed-design variances over independent template edge configurations, and exact minimum rainbow covers on small colored graphs. Fractions are exact throughout.
