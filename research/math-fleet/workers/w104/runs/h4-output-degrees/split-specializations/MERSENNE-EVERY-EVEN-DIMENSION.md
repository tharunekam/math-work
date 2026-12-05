# Single cyclic runs in every even dimension

Let n=2m≥4, q=2^m, and let a monomial exponent have one cyclic run of t consecutive ones in its n-bit expansion, with 1≤t<2m. Output Frobenius rotation lets us place the run at the low end, d=2^t−1. Among permutations of this form only t=n−1 can have differential uniformity four, and it does. The result applies in every even dimension and already follows from the combined 2011 and 2012 results of Blondeau–Canteaut–Charpin and Göloğlu. The elementary signed plane bound in ADDITIVE-FOLDED-QUOTIENTS.md was previously known from Aubry–Rodier. The argument below uses Payne's classification of linearized o-polynomials to obtain a dimension-exact conclusion.

## All tags in the half field

By the folded identity, for z=x²+x≠0,
```
(x+1)^d+x^d = L_t(z)/z,    L_t(z)=z+z²+⋯+z^(2^(t−1)).
```
Every z in F_q has precisely two Artin–Schreier lifts in F_(q²), since the quadratic in x splits over that extension. If two distinct nonzero tags u,v have the same slope, additivity gives the same slope at u+v. The three tags are nonzero and distinct, so give six different inputs. Thus uniformity at most four requires injectivity of the slope on the q−1 nonzero tags.

For a permutation, t is odd: for even t, 3 divides both d and 2^n−1. The value at tag 1 is therefore 1. Suppose the q−1 slopes are distinct and let b be the unique omitted field value. Summing the slopes over all nonzero z gives b, since the sum of the entire field is zero for q≥4. The same sum yields the coefficient of z in the reduced linearized L_t, since all other monomials z^(2^j−1), 1≤j<m, have zero multiplicative-group sum.

If t≤m the coefficient is 1. That slope was attained at 1, a contradiction. If t=m+r with 1≤r<m, exponents reduce cyclically modulo m, giving
```
L_t(z) = z^(2^r) + z^(2^(r+1)) + ⋯ + z^(2^(m−1)).
```
Hence b=0, so L_t(z)/z permutes F_q^*. The additive L_t has no nonzero zero; it is a permutation of F_q, has L_t(0)=0 and L_t(1)=1, and every shifted slope map (L_t(a+z)+L_t(a))/z is the same permutation on F_q^*. Therefore its displayed reduced polynomial is an o-polynomial. Payne's theorem says a linearized o-polynomial must itself be a monomial. The displayed polynomial can have just one term only for r=m−1, hence t=n−1. Its exponent is an output Frobenius rotation of inversion. Inversion on an even-dimensional binary field has differential uniformity exactly four: away from 0 and 1 the equation at a nonzero output b is x²+x=1/b, with at most two solutions, and b=1 has two further endpoint solutions and its two roots in F4.

Even if the unit condition is dropped, each 3≤t≤2m−2 has differential uniformity at least six. Indeed if the nonzero slopes of L_t are injective and b is omitted, the slopes of L_t+bZ permute F_q^*. This shifted linearized polynomial is consequently a permutation. Dividing by its nonzero value at 1 gives a normalized additive o-polynomial. Its reduced form has at least two nonzero coefficients at strictly positive Frobenius indices, independent of the shift, contrary to Payne.

The statement also propagates through exponent inversion modulo 2^n−1 because inverse permutations have the same differential uniformity. The argument uses no classification of APN monomials.

## Independent sources and checks

- C. Blondeau, A. Canteaut and P. Charpin, [Differential Properties of x↦x^(2^t−1)](https://users.ics.aalto.fi/~blondeau/PDF/i3e-BloCanCha.pdf), *IEEE Transactions on Information Theory* 57 (2011), 8127–8137, Corollary 4, showed that exact uniformity four forces the reflected index n−t+1 to be APN. Their Conclusion explicitly records the inverse-only implication from the even-dimensional APN conjecture. F. Göloğlu, [A Note on “Differential Properties of x↦x^(2^t−1)”](https://doi.org/10.1109/TIT.2012.2208447), *IEEE Transactions on Information Theory* 58 (2012), 6986–6988, proved that conjecture for every even n using the reversed Dickson polynomials and Payne. The folded polynomial P_d is the classical reversed Dickson polynomial D_d(1,Z). Together these published results give the full ordinary four-uniform conclusion. The direct derivation recorded here supplies a route to formal verification.
- The linearized o-polynomial theorem is Lemma 2.3 in F. Caullery and K.-U. Schmidt, [On the classification of hyperovals](https://doi.org/10.1016/j.aim.2015.07.016), *Advances in Mathematics* 283 (2015), 195–203, citing Hirschfeld, Theorem 8.41, and the original work of S. E. Payne.
- The sibling W104 elementary determinant proof derives the required support obstruction by principal minors. The two arguments do not require each other's hypotheses.
- FoldedMersenne.lean proves for every binary field, arbitrary exponent parameter t, and every field input that its derivative times its tag equals L_t of that tag. It then proves that two equal-output inputs give a third at their sum whenever the third tag is nonzero. This Lean file covers the folded-identity and additive-closure stages. Its local Lean 4.33.1 axiom audit is in folded-mersenne-kernel.log.
