# The full exceptional set for differentiation and a class of individual zero derivatives

Let μ be the limiting probability law of φ(n)/n and F its continuous distribution function. Define

    B = {x∈(0,1) : limsup_(h↓0) μ([x−h,x+h])/h > 0}.

Because F is increasing and continuous, the complement of B in (0,1) is exactly the set where F has ordinary derivative zero. In particular B includes points of infinite upper density as well as points of finite positive derivative.

**Theorem.** Let w(t)≥1 be nondecreasing for large t, and suppose g(h)=h w(log(1/h)) is a Hausdorff gauge near zero. If ∫₁^∞ w(t) dt/t² is finite, then B has zero Hausdorff g-measure. For example, for every ε>0 one may take

    g(h) = h log(1/h) / [log log(1/h) · (log log log(1/h))^(1+ε)]

at sufficiently small h. Another choice is h log(1/h)/(log log(1/h))^(1+ε). The separate σ-finite result at the larger gauge h log(1/h) applies to the subset with finite upper and positive lower density.

**Individual-point consequence.** Force the binary digits at positions 2^(2^j), j≥0, to zero, and fill the other positions in order with any Martin-Löf random fair-bit sequence. At *every* resulting real x the derivative F′(x) exists and equals zero. These reals form a subset of a computably described closed Lebesgue-null set, so the usual Lebesgue randomness hypothesis for differentiability theorems does not apply to them. The conclusion concerns all radii approaching zero.

## A uniform neighborhood estimate

For n≥1 let D_n be the closed subset of [0,1] on which

    |r_d−x|≥1/[n d (ceil(log₂(2d)))⁴]    for every squarefree d≥1,  r_d=φ(d)/d.

Use D_{n,W} for the finite version with d≤ceil(W). For t=2^K, W=√t, every fixed C₀, and any finite terminal cutoff Y, the [prime-bin argument](critical-hausdorff-gauge.md) gives

    P(dist(R_Y,D_{n,W})≤C₀/t) ≪_(n,C₀) 1/log t.

Here R_Y is the finite Euler product over primes below Y. The same proof applies with the fourth power in the separation: while the previous product d<W, a hit forces r_d to exceed the witness and r_d−r_m ≫_n 1/[d log⁴(2d)]. After the last bad bin this requires the next selected prime p to satisfy p/log(2p)≪_n d log⁴(2d), hence p≪_n d log⁵(2d). The [uniform dense-prefix estimate](dense-prefix-stopping.md) applies with exponent five. The expectation summed over the candidate last bad bin depends only on the constant and on n. None of these estimates restricts the value of Y or needs the separation tests beyond W. If the total selected product is smaller than W, a hit itself contradicts the tested separation for sufficiently large t.

With Y=t⁶ the expected difference between the finite prefix and the full product X is at most ∑_(m≥Y)1/m²≤1/(Y−1). Thus

    μ({y : dist(y,D_n)≤C₀2^(−K)}) ≪_(n,C₀) 1/K,

by Markov at distance 2^(−K). This estimate controls the mass of a single neighborhood throughout an entire block of fine spatial scales.

## Covering all large-density scales at once

Fix n and c>0. For all x∈D_n and integers K≤k≤2K, consider those balls of radius h=2^(−k) centred at x whose μ-mass is at least ch. A disjoint subfamily has fixed dilates covering every such centre. To see this, work from the largest radius to the smallest and at each radius choose a maximal disjoint subfamily compatible with the earlier choices. There are finitely many selected balls because radii have a common positive lower bound and all centres lie in [0,1]. A rejected ball meets a selected ball of at least its own radius. The closed endpoints are harmless since μ has no atoms. The total radius of the selected balls is at most c^(−1) times their total mass. All are in the same 2^(−K) neighborhood of D_n, so

    ∑_(selected balls) h ≪_(n,c) 1/K.

The resulting g-cost is at most O_(n,c)(w(2K log 2 + O(1))/K). The sum of these bounds for K=2^j converges, by monotonicity and the integral hypothesis on w. Every x∈B∩D_n has such a ball in infinitely many blocks for some c=1/m>0: a radius with positive quotient can be enlarged to the next dyadic radius, losing at most a factor two. Taking the covers over a tail of blocks and then the countable union over m proves g-nullity on every D_n.

The complement of the union of the D_n is contained in the union of the attained ratios and the points lying infinitely often within 1/[d ceil(log₂(2d))⁴] of some r_d as d tends to infinity. The attained ratios are countable. Monotonicity and the integral criterion imply w(t)=O(t), by integrating from t to 2t. Thus the total g-cost of the approximation intervals with d≥D is O(∑_(d≥D) 1/[d log³(2d)]), tending to zero. This completes the proof of the Hausdorff theorem for B.

## Effective packing for the sparse binary law

Let ν be the law that fixes the specified digits and fills the rest with independent fair bits. A binary cylinder of length k has mass at most 2^(−k+floor(log₂ log₂ k)+1) for k≥2. Decomposing intervals at a matching dyadic scale gives

    ν(I) ≪ |I| log log( e^e / |I| ).

In particular the ν-masses of the rational open approximation intervals of radii 2/[d ceil(log₂(2d))⁴] have a finite sum. Their preimages under the computable bit-insertion map form a Solovay test: they are uniformly effectively open in the fair filling and the sum of their fair probabilities is finite. Such a test contains a Martin-Löf random filling in only finitely many events. Each fixed rational can also be excluded, because the mass of its shrinking computable neighborhoods tends effectively to zero. Thus every such x belongs to some D_n.

To exclude large symmetric quotients on this D_n at *all* sufficiently small scales, use one common finite law R_Y, Y=2^(6K), for every k in a block K≤k≤2K. Enumerate all dyadic cells I of width h=2^(−k) at these levels that meet D_{n,√(2^K)} and for which the closed interval I enlarged by 2h on both sides has prefix mass at least c h. Both tests are decidable by finite rational arithmetic. If x∈D_n produces a full ball of mass ≥2ch around itself at this scale, its dyadic cell is accepted for sufficiently large K: the probability that the prefix overshoot exceeds h is at most 1/[(Y−1)h]=O(2^(−4K)), uniformly o(h) even at the smallest h.

Choose, greedily from largest to smallest, a disjoint family of the accepted enlarged intervals. Slightly enlarged fixed dilates of this family are rational open intervals covering all accepted cells, since rejected intervals intersect selected intervals at least as long. Their prefix mass uses atoms within O(2^(−K)) of the same finite separation set D_{n,√(2^K)}. The uniform finite-prefix estimate bounds that total mass by O_n(1/K). As each chosen interval has mass ≥ch, the sum of its underlying cell widths is O_(n,c)(1/K). Every open dilate therefore contributes ν-mass O(h log(2K)) by the displayed cylinder estimate, uniformly for K≤k≤2K. The effective open union in this block has ν-mass O_(n,c)(log(2K)/K).

Taking K=2^j makes those masses summable. The preimages form a Solovay test for each pair of integer parameters n and 1/c. A random fair filling therefore belongs to only finitely many bad blocks for each fixed pair. Since it lies in some D_n, the full symmetric quotient tends to zero through every dyadic scale, and monotonicity extends that conclusion to every radius. Both one-sided difference quotients are nonnegative and at most the symmetric quotient. This gives F′(x)=0.

The magnitude of these finite enumerations affects no claim of computational efficiency: decidability is used to turn the covers into effective open tests. This is a paper proof. It leaves the original Erdős question open at points outside the proved classes. [Earlier differentiation results for computable functions](https://www.cs.auckland.ac.nz/~nies/papersnew/BrattkaMillerNies_RandomnessDifferentiabilityTAMS.pdf)
