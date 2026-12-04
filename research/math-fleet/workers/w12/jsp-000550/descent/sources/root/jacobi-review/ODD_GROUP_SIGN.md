# An exact quadratic ideal symbol without factoring its norm

This lemma supplies an arithmetic tool for the proposed local pairing
calculation. It does not itself compute any Selmer pairing.

## Finite abelian groups

Let A be the direct sum of Z/d_i for i=1,...,r, with positive odd integers
d_1 dividing ... dividing d_r. Let T be an integer matrix acting on column
coordinates. It is an endomorphism precisely when d_i divides T_ij*d_j
for every i,j. Suppose it is an automorphism. Put d_0=1 and let T_i be
the trailing principal block with indices i,...,r. Then

    sign(T acting as a permutation of A)
      = product_(i=1)^r Jacobi(det(T_i), d_i/d_(i-1)).                 (1)

Every displayed numerator is coprime to its denominator. A denominator
one contributes one, even if that particular trailing determinant is
zero. Arbitrary integer lifts of the same endomorphism give the same
answer. The binary Jacobi algorithm and exact integer determinants
evaluate (1) without factoring any d_i.

Here is a proof. If H is an invariant subgroup of an odd finite abelian
group, the sign of an automorphism is the product of the signs on H and
on A/H. Choose coset representatives. On each fiber the map is a
translation followed by the map on H. Every translation of an odd
group has only odd cycles, hence sign one. The number of fibers and
the size of a fiber are odd, so the standard sign rule for permuting
fibers gives the asserted product.

Decompose A into its primary components and apply that observation to
the successive p-power filtration of each component. Write
e_i=v_p(d_i), so e_i is nondecreasing. On the layer p^j A/p^(j+1) A,
the active coordinates are exactly those with e_i>j. The endomorphism
divisibility conditions make all entries pointing from a smaller
exponent to a larger exponent divisible by the necessary p-power.
Consequently the layer matrix is precisely the trailing block modulo p.
For e_(i-1)<=j<e_i this is T_i. Its determinant is nonzero modulo p,
because the induced map of the layer is an automorphism.

For a linear automorphism of an F_p-vector space, with p odd, its
permutation sign is the Legendre symbol of its determinant. Elementary
transvections have only cycles of lengths1 andp and hence have sign1.
For a diagonal scalar b, the sign is that of multiplication by b on F_p,
repeated an odd number of times. That latter sign is b^((p-1)/2): take
the ratio of the Vandermonde products before and after the permutation
of the p elements, reduce modulo p, and use b^(p-1)=1. Since both signs
are +1 or-1 and p is odd, this determines the sign as an integer.
Transvections and diagonal scalings generate the full linear group.

Thus the p-primary contribution is the product over i of
Legendre(det(T_i),p) raised to e_i-e_(i-1). Multiplying over p gives
exactly (1), by the definition of the Jacobi symbol. This proves the
formula and all its unit claims. The same argument shows that the
endomorphism is an automorphism if and only if those determinant-unit
conditions hold, so the implementation rejects nonautomorphisms as well.

## Ideals in a number field

Let O be the full ring of integers of a number field, I an integral ideal
of odd norm, and b an algebraic integer which is a unit modulo I. The
quadratic ideal Jacobi symbol is

    (b/I) = product_(P^e exactly dividing I) (b/P)^e.

This equals the sign of the permutation multiplication by b on O/I.
For each prime ideal P, the successive layers P^j/P^(j+1) are
one-dimensional over the residue field F_q. Multiplication by b on each
such layer has sign b^((q-1)/2), the quadratic residue character. This
also follows by the vector-space argument over the underlying F_p:
the determinant is the residue-field norm. There are e layers.
The odd-group sign product across layers and across primary ideals
therefore gives the displayed ideal symbol.

In an integral basis, let H be an ideal matrix with columns generating I,
and let B be the integer matrix for multiplication by b. If
U*H*V=D is a Smith decomposition with U,V unimodular, then the quotient
coordinates are U times the original coordinates. Its multiplication
matrix is T=U*B*U^(-1). Arrange D's positive diagonal in ascending
divisibility order, applying the same row permutation to U, and apply
(1). This computes (b/I) with exact integer arithmetic only. A proposed
Smith decomposition must be checked by UHV=D and determinant(U),
determinant(V) in {+1,-1}; no unchecked basis convention is allowed.

The local pairing application still requires a proof of its finite
support, its reductions to such ideal symbols, and all exceptional
local contributions. Those are separate from this lemma.

## Implementation and independent controls

jacobi_sign.py uses checked integer Bareiss determinants and the binary
Jacobi algorithm. It validates invariant factors and the endomorphism
condition. verify.py compares its answer with the independent definition
(-1)^(number of elements minus number of permutation cycles), exhaustively
on the stated small groups and on further fixed sampled mixed-exponent
groups. Arbitrary matrix lifts are also compared.

Additional controls use actual ideal HNFs in Z[sqrt(-5)], with independently
enumerated coset permutations. PARI supplies only candidate Smith matrices;
Python verifies their exact identities and unimodularity before using them.
No class group, prime-ideal factorization, or unproved hypothesis enters.
The general statement is proved above; finite controls only validate the
implementation and conventions. Run verify.py with --gp pointing to the
PARI executable and its usual runtime library path.
