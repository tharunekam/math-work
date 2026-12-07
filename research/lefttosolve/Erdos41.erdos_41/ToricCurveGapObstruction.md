# A rational dilation obstruction for all bounded-degree toric curve models

Let K=F_Q and let C be a geometrically irreducible curve of projective degree at most Δ in the split multiplicative torus T=(G_m)^b. Let A⊂C(K) be an ordinary multiplicative B₃ set of size n≥cQ, with c>0 fixed. Write D_A={x/y:x,y∈A, x≠y}. For fixed coprime positive r,s with different prime-to-characteristic parts r₀,s₀, the number of scaled four-site comparisons

    (z,w)∈D_A² with z^s=w^r

is O_(b,Δ,r,s)(Q) for all sufficiently large Q. Thus among n(n−1) proper ordered gaps, only a vanishing fraction have such a rational match. The statement is uniform as C varies with Q under the degree bound. For cubic-sized row models the relevant ambient dimension is three. If s has at least two different prime divisors then a fixed scale s fails the Frobenius test in every characteristic. This rules out uniformly dense tripling-style chain constructions at that scale throughout this toric curve class. The physical integer implication applies when the model maps directed integer gaps injectively to its finite group.

## Comparing power images of an irreducible torus variety

Let X be any geometrically irreducible closed subvariety of dimension d in a torus over an algebraically closed field of characteristic p. Write H for its reduced stabilizer under torus translations, t=dim H, and m₀=m/p^v_p(m). With projective degree in the usual torus coordinates [1:x₁:…:x_b],

    deg([m]X)=m₀^d deg(X) / |H∩T[m₀]|.

Here [m] raises every coordinate to the m-th power. The purely inseparable characteristic power sends X to its Frobenius conjugate of the same degree and preserves the cardinalities of its prime-to-p stabilizer torsion. For the prime-to-p map, a generic point x of X has xζ∈X for a kernel element ζ precisely when ζ stabilizes X: each nonstabilizing translate meets X in a proper closed set, and only finitely many ζ are involved. The restricted map is generically separable since the ambient power map is étale. Thus its generic degree is |H∩T[m₀]|. Pulling back d generic projective hyperplanes under the finite coordinate power map multiplies the intersection degree by m₀^d, proving the formula. This uses the usual toric stabilizer-degree identity with the characteristic-Frobenius part separated. [Amoroso, degree formula (5), p. 6](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/01.pdf).

Since H⁰ is a t-dimensional torus and H has finitely many components,

    m₀^t ≤ |H∩T[m₀]| ≤ |H/H⁰| m₀^t.

If [r]X is a translate of [s]X, commutativity of the power maps shows by iteration that [r^k]X is a translate of [s^k]X for every k. Translations preserve projective degree. The two estimates and k→∞ then give r₀^(d−t)=s₀^(d−t). When r₀≠s₀ this forces d=t, in which case X is a translate of H⁰: it contains the H⁰-orbit of any one of its points and that closed orbit has the same dimension. Thus every non-coset irreducible variety distinguishes two unequal separable dilation scales, even allowing an arbitrary translation.

## Applying the test to actual pair differences

Take X to be the closure of C/C inside T. It is irreducible, contains 1, and has dimension at most two. If its dimension is one, every C/y is the same irreducible curve X because each has full dimension inside X; consequently C and X are translates of a one-dimensional subtorus. If instead X has dimension two and is a torus coset, containing 1 makes it a subtorus as well. In either case for a₀∈A we have A⊂a₀X. All unordered triple products of A then lie in a coset of X(K) of size at most (Q−1)². Indeed a connected subtorus of a split torus is specified by a saturated integer character lattice and is itself split. This contradicts binom(n+2,3)≤(Q−1)² when n≥cQ and Q is large. Hence X is a non-coset surface.

Its degree is at most 2bΔ². The quotient map C×C→X is given by coordinates u_i∏_(j≠i)v_j for 0≤i≤b, hence by bidegree (1,b). Two generic hyperplanes on the image pull back to divisors whose intersection number on C×C is 2b(deg C)². Equivalently one can compute on the smooth model of each projective curve; removing base points can only decrease the image degree. The quotient map is generically finite since the image is a surface.

The two power images [s]X,[r]X are distinct surfaces by the preceding stabilizer argument. Their proper intersection in T has dimension at most one, with total component degree at most (2bΔ²)²(r₀s₀)² by the projective Bézout inequality. An affine curve component of degree δ has at most δQ rational points here: choose a nonconstant coordinate on it and intersect with its Q possible coordinate-value hyperplanes. The argument works even for geometric components not defined over K. Isolated points contribute at most their degree sum. Each common value has at most s₀^b r₀^b preimage pairs in the ambient torus. This gives, for example, the explicit bound

    (2bΔ²)² (r₀s₀)^(b+2) (Q+1).

No estimate for the point count on C itself is required because the dense site row is an input. At a pure Frobenius ratio the power images can coincide. The complete cubic and quartic line classifications in *CubicGapCrossRatio.md* and *QuarticGapCrossRatio.md* handle the equality cases for those specific nonsplit models.
