# Gaussian cross norms also represented by x² + 2y²

Let A and B be finite subsets of one global Gaussian lattice Z[i]. Their supporting squares have side length T ≥ 2 and may have different centers. Suppose |A| = |B| = n and that for every a ∈ A and b ∈ B there are integers u,v satisfying

    |a−b|² = u² + 2v².

Then n ≤ C T log(2T) for an absolute C. Integer points of two disjoint colors on a single horizontal line give n ≥ ⌊T/2⌋ for arbitrarily large T. Thus the exponent of T is sharp. The conclusion restricts the sizes of masks that force simultaneous representation for every pair. The argument gives no lower bound on the palette of an arbitrary Gaussian pair of masks.

## The local fibers at physical box scale

Fix a prime p ≡ 5 mod 8 in [T/2,T]. Since (−2/p)=−1, if p divides u²+2v² it divides u and v and thus p² divides u²+2v². Since (−1/p)=1, fix an integer j with j² ≡ −1 (mod p²). The lift from modulo p exists since the derivative 2j is invertible. Write, for c=(s,t),

    X(c) = s+j t mod p²,       Y(c) = s−j t mod p².

The product of these coordinates equals the Gaussian norm modulo p². They are invertible coordinates because p is odd and j is a unit. For any cross pair a,b with X(a) ≡ X(b) mod p and Y(a) unequal to Y(b) mod p, the norm is divisible by p. The preceding second-form condition therefore gives X(a)=X(b) modulo p².

For r mod p write A_r,B_r for the points with X ≡ r mod p. Uniformly in r, at least one of their cardinalities is bounded by an absolute C₀:

* If B_r is empty the assertion is immediate. If B_r has only one Y residue modulo p, it is contained in one ordinary class modulo p in both integer coordinates. Distinct points then have separation at least p.
* Otherwise choose b₁,b₂ ∈ B_r with distinct Y residues modulo p. Every a∈A_r has Y different from at least one of these residues, so X(a) equals X(b₁) or X(b₂) modulo p². Points in either exact lifted congruence class have mutual Euclidean separation ≥p: for a nonzero difference d=(s,t) in the kernel of X mod p², the positive integer s²+t² is divisible by p².

A p-separated set in a square of side at most 2p has bounded size by packing disjoint disks of radius p/2 inside the square enlarged by p/2 on every side. The bound is independent of the square location. In ideal terms, the lifted kernel is a split Gaussian prime ideal squared. Only the spacing established directly above is used.

## Marginal Fourier energy

Assume n ≥ 8C₀T, since smaller n already satisfies the conclusion. At each residue r assign it to one color with ≤C₀ points in that fiber. For at least one color, say U, at least p/2 residues are so assigned. Their total mass is ≤C₀p ≤n/8. The complementary at most p/2 residues thus carry ≥7n/8 points. If u_r=|U_r|, discrete Parseval and Cauchy–Schwarz give

    ∑_{k=1}^{p−1} |∑_{c∈U} exp(2πi k X(c)/p)|²
      = p∑_r u_r² − n²
      ≥ (2(7/8)²−1)n².

Here in the exponential X is reduced modulo p. The contributing color can differ with p.

## Isotropic frequency separation and the large sieve

Define the nonzero frequency vectors for p by ξ_{p,k} = k(1,j)/p mod Z², 1≤k<p. For distinct primes p,q and any m∈Z² the integer vector V=pq(ξ_{p,k}−ξ_{q,l}−m), using arbitrary representatives, is nonzero: reducing its first coordinate modulo p shows otherwise. Modulo p it is a scalar multiple of (1,j_p), and analogously modulo q of (1,j_q). Thus its positive squared length is divisible by pq. The Euclidean torus distance between the two frequencies is at least 1/√(pq). At the same prime, apply the same calculation with common denominator p and k−l nonzero to get at least 1/√p. All frequencies in the union are therefore separated by at least 1/(√2 T) in torus sup norm. These are exactly the nontrivial characters of the base split-coordinate maps; no full family of modulus-p² frequencies enters the estimate.

For clarity, for any frequency set Ξ with this separation and weights f on integer points supported in a square of side T,

    ∑_{ξ∈Ξ} |∑_c f(c) exp(2πi c·ξ)|² ≤ C T² ∑_c |f(c)|².

One direct proof uses duality. For a square centered at h take a constant multiple of the nonnegative product over the two coordinates of sinc²((x_l−h_l)/(8T)), with sinc(t)=sin(πt)/(πt). It majorizes the square indicator and its Fourier transform is supported in [−1/(8T),1/(8T)]². Its total mass is O(T²). By Poisson summation (equivalently the periodic triangle-kernel identity), its sum over Z² against exp(2πi c·(ξ−η)) vanishes when ξ and η differ and is O(T²) on the diagonal. This bounds the dual quadratic form and proves the displayed inequality. An axis-aligned bounding square of side O(T) gives the same result for rotated boxes.

Apply the bound separately to f=1_A and f=1_B over all the frequencies. The energy lower bound at each prime and the upper bound for both colors give

    n² · #{p∈[T/2,T]: p≡5 mod 8} ≤ C T² n.

The prime number theorem in the fixed progression 5 mod 8 gives ≍T/log T primes in this dyadic interval. This proves the result for all large T; an enlarged absolute constant covers bounded T. A formulation of the fixed-modulus prime number theorem is given in Andrew Sutherland, MIT 18.785, Problem Set 9 (2015), Problem 4: https://math.mit.edu/classes/18.785/2015fa/ProblemSet9.pdf .

The proof needs only the individual implications p∣|a−b|² ⇒ p²∣|a−b|² at the selected primes. Empty fibers, coinciding points across colors, and arbitrary correlations between congruence classes are all allowed. This is an ordinary mathematical result for the worker's construction search. It neither settles the equal-size Erdős distance asymptotic nor asserts novelty.
