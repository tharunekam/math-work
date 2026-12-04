# Sparse, nonconsecutive digit correlations in critical B₃ prefixes

This is a written partial theorem for the exact root (not a root proof). It strengthens
the bounded consecutive-block bias theorem in DissociatedSpectrum.md to arbitrary
bounded-size sets of positions, allowing their spans to grow with the height. In
particular, uniformly dense prefixes cannot have arbitrarily many independent
sparse digit constraints, even if each constraint links widely separated positions.

## Theorem

Fix integers b ≥ 2 and s ≥ 1, and δ > 0. Let P ⊆ [0,N] be a nonempty finite
integer B₃ set, N ≥ 1, m = |P|. Let J be the positions j ≥ 0 with b^(j+1) ≤ N.
Use leading zeros. A nonempty subset E ⊆ J of size at most s is **bad** if some
prescribed joint digit pattern on E has frequency differing from b^(-|E|)
by at least δ under the uniform distribution on P.

There is a constant K = K(b,s,δ) such that every family of k pairwise disjoint
bad sets satisfies

    k ≤ K log(24 N / m³).                                     (1)

Consequently there is a set F ⊆ J with |F| ≤ s K log(24 N/m³) such that
every subset of J \ F of size at most s has every joint pattern within δ of
its uniform frequency. Thus along all critical prefixes m ≥ c N^(1/3)
one can delete a uniformly bounded number of positions and obtain approximate
s-wise independence simultaneously over all the remaining positions. The
deleted positions may depend on the prefix.

Equivalently, if there are k disjoint sparse digit constraints each excluding
at least one fixed-size joint pattern, then

    m ≤ 24^(1/3) N^(1/3) exp(-k/(3K)),

using δ = b^(-s). This includes sparse parity checks whose variable supports
have large matching number, not just omitted individual digits or consecutive
blocks. No assumption is made about digits in the gaps between the positions.

## 1. Fourier witnesses on arbitrary digit tuples

For each bad E = {j_1,...,j_t}, t ≤ s, consider the distribution on the t-torus
of (a/b^(j_i+1) mod 1)_{i=1}^t for a uniform in P. A digit pattern is a product
of the half-open intervals [d/b,(d+1)/b). There are finitely many such boxes
for t ≤ s. For constants H ≥ 1 and η > 0 depending only on b,s,δ, some
integer vector h=(h_1,...,h_t) with |h_i| ≤ H and h ≠ 0 satisfies

    | E_a exp(2πi a Σ_i h_i / b^(j_i+1)) | ≥ η,

and the rational frequency can be chosen nonzero modulo 1 whenever the
exponents j_i+1 are all at least L, for a sufficiently large constant L
defined below, **after excluding integer-valued relations** as follows.

There is an important qualification here: the full t-torus distribution may
have deterministic Fourier relations when positions are close. Therefore the
reference law for the witness is not Haar on the t-torus. It is the image of
uniform residues modulo b^max(j_i+1). Under this reference law the digit
pattern still has probability b^(-t), including for adjacent positions.

Uniform H,η can be obtained directly by approximating the box from above
and below by continuous functions, then by trigonometric polynomials.
For clarity, the boundary neighborhoods of width ε have reference mass
at most t(4ε+4 b^(-min(j_i+1))) by the individual uniform grids. Choose ε
so that this bound is < δ/8 when min(j_i+1) is sufficiently large.
Use continuous upper and lower cutoffs for each coordinate, take products,
and uniformly approximate those continuous products to error < δ/16 by
trigonometric polynomials. The products bound the indicator pointwise.
The integrals of the cutoffs under the reference law differ from the box
probability by at most the boundary-neighborhood mass. A discrepancy ≥ δ
therefore gives a difference of at least δ/2 in the expectation of one of
the two polynomials (decrease the approximation error if necessary).
There are only finitely many polynomials, one pair for each box and t ≤ s.
A nonconstant character with frequency not integral must contribute:
the integral-frequency characters are identically one under both laws,
and every nonintegral one has zero reference expectation by orthogonality.
Bound the sum of the absolute polynomial coefficients by a fixed constant
to obtain η. H bounds all their coordinate frequencies. This avoids the
incorrect inference that arbitrary close digit positions give Haar on the
full torus.

Choose L large enough that the above boundary estimate holds for all
exponents ≥ L, and b^L > sH. The choice is noncircular: choose the cutoff
width, polynomials and H first, then enlarge L for both requirements.

## 2. Packing the witness frequencies without carries

From a pairwise disjoint family of k bad sets, discard those meeting
{j : j+1 < L}. At most L-1 are discarded. Greedily take a subfamily in which
positions from distinct sets have distance at least L. Each selected set
conflicts with at most s(2L-1) sets (count the possible nearby positions,
each of which belongs to at most one set). Thus the selected size M satisfies

    k ≤ (L-1) + (1+s(2L-1)) M.                              (2)

Choose one nonintegral rational witness θ_E from section 1 for each selected
set. The characters θ_E are dissociated: no nonzero signed sum with
coefficients in {-1,0,1} is integral.

Proof: sort the exponents e=j+1 of the positions in a proposed signed sum
and split them into clusters at gaps ≥ L. Each cluster is contained in one
selected set, since positions in different sets are separated by at least L.
Within a cluster C with bottom exponent u and top exponent v, its contribution
has the form n_C/b^v, where

    n_C = Σ_{e in C} ε_E h_e b^(v-e),  |n_C| ≤ sH b^(v-u).

Discard zero-numerator clusters. A nonzero sign on E leaves at least one
nonzero cluster because θ_E is nonintegral. Take the highest remaining
cluster, with exponents u,v. All lower cluster exponents are at most u-L.
After multiplying the signed sum by b^v, all those lower contributions
are divisible by b^(v-u+L). The numerator of the highest cluster is
nonzero and has absolute value strictly less than that modulus, since
b^L > sH. An integral signed sum would likewise be divisible by this
modulus after multiplication, because u≥L. Contradiction.

This is exact integer arithmetic and can also be viewed as the leading
radix step of the checked FrequencySeparation.lean, applied to the grouped
cluster coefficients. Unlike separating individual Fourier witnesses by
their reduced denominator alone, it allows long internally nonconsecutive
supports and handles cancellation within a cluster explicitly.

## 3. Riesz bound and the exceptional-position theorem

Set q to the largest power of b at most N, so all the witnesses are
characters of Z/qZ. Let p be the uniform law on P projected modulo q and
τ=p*p*p. Since each integer triple sum has at most six ordered
representations, pointwise τ ≤ C times uniform measure with

    C = 6(3N+q)/m³ ≤ 24N/m³.

For completeness, for a dissociated family of characters χ let
a_χ=|p̂(χ)|³ and rotate χ so X_χ=Re(rotated χ) has τ-mean a_χ.
The product T=Π(1+a_χ X_χ/2) has uniform mean one by dissociation,
hence τ-mean at most C. The inequality log(1+y)≥y-y² for |y|≤1/2
gives E_τ log T ≥ Σ a_χ²/4. Jensen then gives

    Σ |p̂(χ)|⁶ ≤ 4 log C.

Each selected witness has |p̂|≥η. Consequently M ≤ 4 η^(-6) log(24N/m³).
Combine with (2). Since the elementary ordered triple count gives
m³ ≤ 6(3N+1) ≤ 24N, one still needs a strictly positive lower bound
on the logarithm to absorb L-1. Such a bound follows from the *unordered*
triple count: choose(m+2,3) ≤ 3N+1, hence m³ ≤ 18N+6. For N≥2 this is
≤21N. For N=1 there are at most two points, giving m³≤8. Thus
log(24N/m³) ≥ log(8/7)>0 for all N≥1. Absorb L-1 into K and obtain (1).

Finally, take a maximal pairwise disjoint subfamily of the bad subsets.
Its union F has size at most s times its cardinality, and meets every bad
subset by maximality. This proves the simultaneous exceptional-position
conclusion. It does not depend on the number of candidate digit tuples.

## 4. What this excludes, and what it does not

For a hypothetical infinite B₃ sequence with a_i ≤ D(i+1)³, the
prefixes at height a_i are critical with c=D^(-1/3). For each fixed
b,s,δ, the number of positions that must be removed to make *all*
s-coordinate patterns approximately uniform remains bounded along
those prefixes. In particular, a proposed digit-code construction
having an unbounded matching of fixed-arity parity or consistency
checks (each with a fixed discrepancy) cannot supply a counterexample.

For an infinite set whose sparse constraints hold on every element
(or eventually on every element for each fixed constraint), take any
finite disjoint collection of such constraints and then a sufficiently
large critical prefix. The same argument bounds the collection uniformly,
even for position-dependent finite exceptions.

This addresses a limitation of the earlier digit-block theorem: its
consecutive-block tests do not see a constraint linking far-apart digits.
It still does not force the unrestricted exact B₃ prefix tree to have
such a constraint. High-arity correlations with arity growing with the
height, and correlations with a common small hitting set, remain possible.
The continuum countermodel and the Sidon countermodel do not supply
the missing exact B₃ contradiction. No official checker verdict or
new kernel-checked declaration for the complete theorem is asserted.
