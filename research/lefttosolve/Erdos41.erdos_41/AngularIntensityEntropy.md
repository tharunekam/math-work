# Uniform information dimension of the Fourier intensity of any B₃ row

Let A be any integer B₃ row, let Σ|w_a|²=1 with max |w_a|²≤1/2, and set X=Σ_a w_a e(aθ), U=|X|² on a uniform circle angle. For an arbitrary fixed grid origin, let H_j(U) be the Shannon entropy in bits of the dyadic cells of width 2^(−j). For every 0≤j≤k,

    H_k(U)−H_j(U) ≥ floor((k−j)/13)/1000 − 2.

The same bound holds for every weak limit of these intensities. Thus all such limiting laws have lower information dimension at least 1/13000, regardless of frequency diameter or separation of scales. More generally it gives the same asymptotic entropy-growth slope on any moving pair of resolutions k−j→∞. For an individual finite nonconstant trigonometric polynomial the intensity already has a density. The uniformity over rows and moving resolutions is the content here.

## A shift with controlled increment at every amplitude scale

Write ρ(t)=Σ |w_a|² e(at). Its squared norm averaged on the circle is Σ |w_a|⁴≤1/2, while ρ(0)=1. By continuity, for each 0<σ≤1/2 there is t with 1−|ρ(t)|²=σ². Let Y be X at this shift times a constant phase chosen so that the coefficient inner product of Y and X is |ρ(t)|. The variables U and V=|Y|² have exactly the same law. For W=V−U,

    EW²=2σ²,                   E|W|³≤48σ³.

Indeed the nonzero directed site differences are unique, so orthogonality in the expansion of V−U gives EW²=Σ_(a,b)|w_a|²|w_b|²|e((a−b)t)−1|². For any Fourier coefficient vector c on A, triple uniqueness gives ||Σ c_a e(aθ)||₆≤6^(1/6)||c||₂. The pointwise bound |W|≤|Y−X||Y+X| and Hölder give ||W||₃≤6^(1/3) sqrt((2−2|ρ|)(2+2|ρ|))=2·6^(1/3)σ.

Consequently P(|W|>σ/4)≥(2−1/16)³/48²>1/320: on the complementary event the square contributes at most σ²/16, and on the indicated event use Hölder with the third moment. All claims here concern scalar amplitudes. The shift is allowed to depend on the row and the chosen scale.

## A nested grid and a modal subcell bound

For a coarse grid of width w=2^(−j), j≥0, take σ=w/2048. Fix a common uniform random grid origin s in [0,1), independent of the two coupled values. The chance U and V fall in different coarse cells is at most E|W|/w≤sqrt(2)/2048. On |W|>σ/4 they must be in distinct fine cells of width σ/4=w/8192=2^(−j−13). Therefore averaged over s their probability of being in the same coarse cell but different fine cells exceeds

    1/320−sqrt(2)/2048 > 1/500.

For each coarse cell C choose one most likely fine subcell under the common marginal law (break ties by grid order). If U,V have the same coarse label and different fine labels, at least one of their labels is nonmodal. The probability of this event is at most twice Σ_C P(C)(1−max_f P(f|C)). The conditional Shannon entropy in each C is at least −log₂(max_f P(f|C))≥1−max_f P(f|C). Thus the entropy increment from j to j+13, averaged over the common origin, is ≥1/1000. Coordinate entropies here are finite; floor(U) has bounded mean and consequently bounded entropy, for instance by comparison with a geometric distribution.

Telescoping along 13-step increments, using refinement monotonicity for leftovers, proves the stated bound for averaged entropies. The entropies at the same mesh but two different origins differ by at most one bit since each interval in either partition meets at most two intervals of the other of positive overlap (use the same half-open convention at endpoints). This costs at most two bits over the two endpoints and gives the fixed-grid assertion.

At each fixed σ one may pass the coupling (U,V) to any weak limiting law by tightness. The second increment moment passes exactly by uniform third moments; the third upper bound passes by lower semicontinuity. The two marginals are the given limiting law. Thus all the coupling and grid arguments work directly on that law even when it has atoms at some fixed grid endpoints. Entropy growth alone does not exclude radial atoms or assert Hausdorff dimension of full-measure sets.

## Localizing radial dispersion to Bohr-measurable events

Let (X,ζ) be a joint angular limit with arbitrary countably many moving character marks as in [SidonConditionalAngularLaws.md](SidonConditionalAngularLaws.md), now with infinitesimal weights. For every fixed countable S⊂[0,∞) and every measurable event E in ζ,

    P(E and |X|² outside S) ≥ P(E)³/576.

In particular almost every conditional radial law assigns positive mass outside any one prescribed countable set. For E the whole space this gives an absolute lower bound 1/576 on the nonatomic part of each unrestricted B₃ intensity limit.

First consider finite S and p=P(E)>0. Use the augmented local frame proof on two columns (the first is v(0)), with increasingly small radii and increasingly many mark coordinates. For each radius, take a subsequence of the original convergent arrays along which the second shifted coefficient vector has correlation limit ρ. The fixed-radius two-column Gram bound gives 1−|ρ|²=σ²>0, while σ→0 as the radii shrink. The limiting mark multipliers β converge to the identity in the countable compact torus, preserve the mark law, and E and its β-translate differ on measure o(1). One can use separate extractions for each of the countably many radii: the unshifted joint law is always the same.

The conditional fourth-moment identity from the cited paper gives E[(V−U)²|ζ]=2σ². In detail, E[U²|ζ]=E[V²|ζ]=2 and E[UV|ζ]=1+|ρ|². In every such coupling ||(V−U)/σ||₃≤2·6^(1/3), by the polarized sixth bound above. Write η=P(E,U outside S). The event E on which either U or V lies outside S has probability at most 2η+o(1) by invariance of the shifted joint marginal and translation continuity of E. When both lie in the finite S, their unequal values are separated by its smallest positive gap. Such unequal values occur with probability o(1) since σ→0; the singleton case has no unequal values. Hence Hölder gives

    2p = E[1_E (V−U)²/σ²] ≤ 4·6^(2/3) (2η+o(1))^(1/3).

Taking the limit gives η≥p³/576. Increasing finite subsets yield the countable result by continuity of probability. This is quantified for a fixed radial set S and arbitrary marked strata E. A countable set allowed to vary with the individual marks would need a different argument.
