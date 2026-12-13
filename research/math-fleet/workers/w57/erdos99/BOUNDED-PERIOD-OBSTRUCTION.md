# Robust bounded-period obstruction to original diameter optimality

Run w57-erdos99-20261205, bounded supporting research; no ownership change and no root proof. Based on the prior thin-strip handoff 942b221eccc28587d4850fa8c4a7bec084504598. Written mathematics, not Lean checked or independently reviewed.

## 1. Uniform periodic-template counting

Write rho*=2/sqrt(3), kappa=pi/(2 sqrt(3)). Fix positive constants a,b with a<=b. A template P is a unit-separated periodic set consisting of m distinct cosets of B Z^2, where both singular values of the real invertible 2x2 matrix B lie in [a,b]. The density is rho=m/|det B|. The classical planar packing density bound gives rho<=rho*. The number of motifs m is bounded by rho* b^2, and a nonempty template has rho>=1/b^2. Translations, rotations and motifs may all vary within this class. For every compact convex body K of diameter d, as d tends to infinity,

    #(P intersect K) <= rho pi d^2/4 + o(d),                 (1)

uniformly in K and P for fixed a,b. In particular no fixed periodic cell size or shape is assumed for all runs, but their singular-value bounds must be fixed in the asymptotic statement. This is a one-sided bound relative to the isodiametric maximum, not a general o(d) discrepancy theorem for flat-sided bodies.

Proof. Fundamental parallelograms have diameter <=sqrt(2)b=R. Every cell containing a counted point lies in K+R disk, and the cells have disjoint interiors. Thus the count is at most rho area(K+R disk) <=rho(area(K)+pi R d+pi R^2), by the Steiner formula and perimeter<=pi d. These formulas extend to degenerate convex bodies. Assume (1) fails by a positive fixed multiple of d along a sequence d_j->infinity. Empty templates cannot violate it. The crude cell count then forces area(K_j) >= pi d_j^2/4-O(d_j). Translate each normalized body to contain the origin; by compactness of bounded convex bodies take a Hausdorff-convergent subsequence. Continuity of area, the diameter bound, and equality in the planar isodiametric inequality imply that the limit is a radius-1/2 disk. Recenter it at zero. This normalization translates P as well, which is permitted. We now prove a sharper count for this sequence.

### Fourier estimate on the near-disk sequence

Let L_j=K_j/d_j after these translations. For any sequence of frequencies xi_j with norms bounded above and bounded away from zero, rotate coordinates so that the frequency direction is horizontal. The rotated L_j still converge to the disk. Let f_j(t) be the vertical slice length of L_j at horizontal coordinate t, extended by zero outside its projection. It is nonnegative and concave on its projection interval. It has bounded variation as a function on the line, at most twice its maximum, including possible endpoint jumps.

Write f(t)=2 sqrt(1/4-t^2) on [-1/2,1/2], zero elsewhere. For every compact interval I strictly inside (-1/2,1/2), f_j converges uniformly to f, by enclosing the normalized convex bodies between concentric disks of radii 1/2-o(1) and 1/2+o(1). The enclosure follows from convergence of support functions. Concavity bounds the derivatives on I by the slopes of difference quotients on a slightly larger interior interval. At almost every t in I the derivatives f'_j(t) converge to f'(t): squeeze between left and right secant slopes and then let their lengths tend to zero. (Discard the countable union of nondifferentiability sets, which is null.) Dominated convergence gives L1 convergence of derivatives on I; there are no singular parts on I since concave functions are locally Lipschitz. On the two tails outside I=[-1/2+eta,1/2-eta], the total variation of f_j is bounded by twice the supremum of each tail's slice lengths, including jumps to zero, because each tail is unimodal. These suprema tend to O(sqrt(eta)) by the outer disk bound. The same holds for f. Letting eta decrease proves convergence of the distributional derivative measures df_j to df in total variation. The measure df is absolutely continuous with integrable derivative.

By scaling and integration by parts for BV functions (Fourier convention exp(-2pi i xi dot x)),

    hat(1_Kj)(xi_j)/d_j =
      1/(2pi i |xi_j|) integral exp(-2pi i d_j |xi_j| t) df_j(t).

The translation phase, if any, has unit modulus. Total variation convergence and the Riemann-Lebesgue lemma yield hat(1_Kj)(xi_j)/d_j -> 0. We also have the uniform bound |hat(1_K)(xi)|<=d/(pi |xi|) for any convex K of diameter d, by the same slicing formula and total variation <=2d for its unscaled slice lengths. If we replace K_j by K_j+r disk for a fixed r>0, the normalized bodies converge to the same disk and all these conclusions still hold, with uniform bound using d_j+2r.

### Smoothed count

Choose a nonnegative smooth function phi_r with integral one supported in the closed radius-r disk, r fixed. The convolution F_j=1_(K_j+r disk)*phi_r is at least one on K_j, and is nonnegative everywhere. For each motif c of P_j apply Poisson summation on B_j Z^2+c to F_j. The zero-frequency term summed over motifs is rho_j area(K_j+r disk). Nonzero dual frequencies have form B_j^(-T) k, k in Z^2 nonzero. Their norms lie between |k|/b and |k|/a. For each fixed k the Fourier estimate shows that the corresponding term divided by d_j tends to zero, uniformly in the motif phase (modulus one); number of motifs and reciprocal determinant are bounded. The sum divided by d_j tends to zero by dominated convergence: the crude bound (d_j+2r)/(pi |xi|) and rapid decay of hat(phi_r)(xi) give a summable majorant over k, independent of j. Hence

    #(P_j intersect K_j) <= rho_j area(K_j+r disk)+o(d_j)
                         <= rho_j pi d_j^2/4 +rho* pi r d_j
                            +rho* pi r^2+o(d_j).

Here the second bound uses the isodiametric and Steiner formulas. For every fixed r>0 this holds along the chosen subsequence. Choose r so small that rho* pi r is less than half the assumed violation coefficient. Contradiction. This proves the uniform bound (1). It is independent of the positive disk-surplus input below.

## 2. Genuine strict diameter-shortening criterion

Use the stated disk packing construction of Mingyu Jeong, *Macroscopic Circularity, Bulk Hexagonal Crystallinity, Tensegrity Rigidity, and Symmetry Obstructions for Erdos Problem #103*, Dec 3 2026, equation (8) and proof on pp. 11-13, https://hexagonmath.org/pdf/2612.00324v1 . For disk diameter s>=400000 it gives a unit-separated set of cardinality >=kappa s^2+gamma s, gamma=73/10000. This is an external theorem input, not independently replayed here. The PDF on hexagonmath is the source (the numerical identifier on that host should not be used as an arXiv citation).

Let A be any n-site one-separated configuration of diameter D, P any template in the class of section 1, 0<=epsilon<1/2, and q=#{p in A: dist(p,P)>epsilon}. Choose a nearest template label for each of the other n-q sites. They are distinct: if two labels coincided, the corresponding original sites would be at distance <=2epsilon<1. The label set has diameter <=D+2epsilon. By (1), applied to its convex hull,

    n-q <= rho pi (D+2epsilon)^2/4 + o(D).                   (2)

The o(D) is uniform for fixed a,b and bounded epsilon; label sets with bounded diameter trivially satisfy the desired bound as D->infinity. More explicitly (1) implies a bound for every diameter at most D+2epsilon by taking the supremum of its o(d) remainder over d<=D+1, still o(D). No regular ring, shell, globally coherent triangle chart or preservation of original contacts is assumed.

If A is a genuine original optimizer and D>400000, any disk of diameter s<D with s>=400000 has strictly fewer than n unit-separated sites (otherwise select n and rescale by the attained minimum separation, which is >=1). Applying Jeong's construction and taking s up to D yields n>=kappa D^2+gamma D+1. Combine with (2):

    q >= (rho*-rho) pi D^2/4 + (gamma-pi rho epsilon) D - o(D).   (3)

The bounded term rho pi epsilon^2 is absorbed into o(D). In particular every sequence of optimizers with D->infinity and bounded-period templates has, uniformly in template phase, shape and motifs, at least

    (gamma-pi rho* epsilon) D - o(D)

sites farther than epsilon from the template. For epsilon=o(1) this is >=(gamma-o(1))D. For a fixed template of density strictly below rho*, the quadratic term forces a positive fraction of sites to be exceptions, since n=O(D^2) by disjoint half-unit disks. No hypothesis of triangle-freeness is needed for this necessary condition on original optima.

There is an actual shortening statement independent of assuming A is optimal. If q/D+pi rho* epsilon <= gamma/2 along a sequence D->infinity in the fixed a,b class, (2) gives n<=kappa D^2+(gamma/2)D+o(D). Take s=D-1/1000. The disk construction has >=kappa D^2+(gamma-2kappa/1000)D+O(1) sites. Since gamma/2>2kappa/1000 (kappa<1), it eventually has more than n. Select exactly n sites and rescale by the attained minimum separation if necessary. This gives diameter <=D-1/1000, strictly less than the original D. This is a global exchange, not an assertion that an exact triangle in the replacement exists in A.

## 3. Integrated phase-error consequence and exact scope

For any sequence of original optimizers with D->infinity and any such bounded-period templates, define the sum of distances of the original sites to the template. Integrate (3) with rho replaced in the linear term by rho* and omit the nonnegative density deficit. The layer-cake identity for finite sums gives, with t0=gamma/(pi rho*)<1/2,

    sum_(p in A) dist(p,P)
       >= integral_0^t0 q_t dt
       >= [gamma^2/(2 pi rho*)] D - o(D).

Uniformity in t follows from (2) over diameters <=D+1. This is a robust obstruction to approximation of the original optimizer by one bounded-period pattern in aggregate; the error may be concentrated in O(D) boundary sites. The single-lattice special case can alternatively be obtained directly from Jeong's uniform lattice count, Proposition 2.12, equation (6). The extension to arbitrary bounded-period motifs, and the uniform near-disk Fourier proof, do not follow simply by applying that lattice proposition separately to each coset (doing so would lose the correct density coefficient).

What remains: the n/14 almost-unit triangle packing and the n/19 nonunit matching do not force bounded-period approximation of the entire optimizer with fewer than the linear defect budget. The earlier periodic local no-gain barrier and the long-strip Korn counterexample explain why this is a real missing global condition. No new claim about a universal original exact triangle, a Lean kernel proof, or publication readiness is made. A useful next goal is to turn the actual original-optimizer local charts into a bounded-period approximation with quantitative exceptions, or use the necessary linear phase error to design a nonlocal exchange.
