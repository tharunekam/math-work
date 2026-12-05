# Polylogarithmic integer threading through bounded-degree algebraic templates

Fix an extension degree h≥2, a positive total-degree bound D, and a bounded number of templates. A template at field size q consists of the nonzero elements z in F_(q^h) whose coordinates in some F_q-basis satisfy a nonzero polynomial equation of total degree at most D. The basis, polynomial and field may vary with the prefix. Its logarithmic cloud is an affine image of the discrete logarithms of these z, using a primitive element of F_(q^h).

Suppose arbitrarily long prefixes of an integer set A are covered by the specified number of clouds. Assume the moduli of the clouds used for each infinite stabilized color tend to infinity. Alternatively, require the individual assigned embeddings to be injective, which forces this growth. For fixed h,D there is a finite constant that bounds the number of A-points in every interval of length N by

    O_A((log(N+2))^(T−2)),   T = binom(h+D,D).

Output multipliers may be nonunits. In the special case of affine k-dimensional flats, 1≤k<h, the exponent improves to k. Thus even logarithms of arbitrary affine planes in cubic fields have at most quadratic-logarithmic growth in integer windows under this threading condition. The conclusion is independent of how the field modulus compares with N.

## A finite-term recurrence lemma

Suppose that for cofinally increasing prefixes one has nonzero field coefficients c₁,…,c_t and bases b₁,…,b_t such that

    Σ c_j b_j^a = 0   for every exponent a in the prefix,

and that the orders of every ratio b_i/b_j for i≠j tend to infinity along the stages. Fix t after passing to a subsequence. The one-term case cannot vanish.

Evaluate the countable polynomial ring over the integers in the finitely many coefficient and base variables at these stages. Pass to a diagonal subsequence along which every fixed polynomial is either eventually zero or eventually nonzero. The eventually zero polynomials form a prime ideal, since a product of two eventually nonzero evaluations over fields is eventually nonzero. In the fraction field of the quotient all coefficients and bases are nonzero. The resulting recurrence zero set contains A. Every pair of distinct bases has a ratio of infinite order.

Its zero set cannot contain an infinite arithmetic progression of step d>0. Along that progression the bases b_j^d are distinct, and t consecutive equations are an invertible Vandermonde system on nonzero coefficients. In characteristic zero the Skolem–Mahler–Lech theorem now makes the zero set finite. If the finite-stage characteristics were unbounded, one could take them tending to infinity, obtaining precisely this characteristic-zero contradiction for infinite A.

On a fixed-characteristic subsequence, Derksen's Corollary 1.11 bounds the maximum count in any interval of length N of a recurrence zero set without an infinite arithmetic progression by O((log N)^(t−2)). The theorem applies to a recurrence of order t over an arbitrary field of positive characteristic. The roots are distinct and the coefficients nonzero here. This proves the claimed sliding-window bound for fixed t. For t=3, BoseChowlaIntegerThreading.md separately gives an elementary characteristic-p proof for a single affine line, with an explicit digit-by-digit count.

The characteristic-zero theorem and the positive-characteristic quantitative bound are stated in H. Derksen, “A Skolem–Mahler–Lech theorem in positive characteristic and finite automata,” Inventiones Mathematicae 168 (2007), 175–224, Theorem 1.1 and Corollary 1.11, https://doi.org/10.1007/s00222-006-0031-0.

## From coordinates to exponential terms

Let e₀,…,e_(h−1) be the chosen F_q-basis and write z=Σe_i x_i. The h conjugates z,z^q,…,z^(q^(h−1)) are an invertible K-linear transformation of the coordinate vector (x_i), where K=F_(q^h). Indeed, a dependent set of rows would give a nonzero linearized polynomial Σa_j X^(q^j) vanishing on all e_i. Its F_q-linearity would force it to vanish on the whole field despite its degree being at most q^(h−1)<q^h.

Transform the coordinate polynomial into a polynomial in those h conjugates. It remains nonzero of total degree at most D, with at most T monomials. A monomial with multi-index v becomes z^E_v, where

    E_v = Σ_(j=0)^(h−1) v_j q^j.

For q>D the exponents are distinct for distinct indices by base-q digit uniqueness. They are at most Dq^(h−1). Pass to a fixed pattern of nonzero monomials. In the unit-affine case, absorb the multiplier in a primitive generator g and absorb the logarithmic translation into a common factor z=cg^a. The equation gives a recurrence with bases b_v=g^E_v and nonzero monomial coefficients including the nonzero factors c^E_v. For distinct exponents,

    ord(b_v/b_w) = (q^h−1)/gcd(q^h−1,E_v−E_w)
                 ≥ (q^h−1)/(Dq^(h−1)),

which tends to infinity. Apply the recurrence lemma.

For an affine k-flat, its direction space W is annihilated by a nonzero linearized polynomial L(z)=Σ_(j=0)^k a_j z^(q^j): impose the k homogeneous linear equations at an F_q-basis of W in k+1 unknowns over K. Subtract the value at one point of the flat. This gives at most k+2 distinct monomials, with exponent differences at most q^k=o(q^h). The resulting bound is O((log N)^k). A single point has no infinite injective assignment.

## Covers and consequence

Pass to a diagonal coloring to stabilize assignments to finitely many clouds. On each infinite color, a nonunit output multiplier u can be reduced to finitely many unit-affine phases. Concretely, gcd(u,q^h−1) divides all prefix differences and therefore eventually divides the fixed gcd of the color's differences. Divide by this bounded gcd and invert the reduced multiplier modulo the reduced modulus; the finitely many possible lifts of the resulting source exponent give the phases. The full calculation is in BoseChowlaIntegerThreading.md. Dividing the integer arguments by a fixed positive integer preserves a polylogarithmic sliding-window bound. Finite unions preserve it as well.

Any integer set with a polynomial lower bound on its counting function therefore requires unbounded degree, extension dimension, number of clouds, or a representation outside this class. No bounded-complexity algebraic representation is known for all candidate B3 sequences in the Erdős problem.
