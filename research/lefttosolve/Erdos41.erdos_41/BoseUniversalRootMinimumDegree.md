# Degree three is necessary for a universal Bose parameter root

The cubic-degree [integer polynomial G](BoseFourPointUniversalRoot.md) gives a root of M(s,T) at every common zero of F₀,F₁,F₂ in every field. No polynomial of degree at most two with integer coefficients can have this property. Thus the degree of G in the parameter is optimal.

It suffices to test p=102543251. Over F_p the two parameters s₁=−46443394 and s₂=−79187456, together with s₃=S in the quadratic field F_p[S]/(S²+79455653S+42889320), are all common zeros of the three normalized minors. For s₁ and s₂ any integer-polynomial value lies in F_p. Their only possible roots are respectively 53258434 and 28882333. In each case divide the monic cubic M(s,T)/D by the displayed linear factor. The remaining monic quadratics have discriminants 35826952 and 31294867, respectively, both quadratic nonresidues modulo p.

At s₃ the cubic has three distinct roots, listed below in the basis 1,S. Each row also gives the coefficient list, in ascending powers, of the unique polynomial of degree below four over F_p achieving both prescribed linear-parameter values and that quadratic-parameter value.

| Root at s₃ | Coefficients modulo p |
|---|---|
| 102543250+71051005 S | 13651282, 40695071, 33186614, 61800063 |
| 59641344 S | 40607195, 25414095, 38846076, 26384370 |
| 50048721 S | 9146879, 18335734, 99310777, 18274544 |

The three polynomials are checked by substitution. Uniqueness follows because the difference of two fitting polynomials is divisible by both distinct linear parameter factors and by the irreducible quadratic factor. Their product has degree four. Each row has a nonzero cubic coefficient. Every purported universal integer polynomial of degree at most two would reduce modulo p to a degree-at-most-two polynomial represented by one of these rows, a contradiction.

The [independent verifier](verify_bose_root_degree.js) proves primality by trial division, tests quadratic characters by modular exponentiation, checks all nine minor evaluations and the five possible roots, and verifies every interpolation value. It reads the exact F₀,F₁,F₂ coefficients already stored in the kernel identity. Reproduce with `node verify_bose_root_degree.js`. The [receipt](receipts/bose-universal-root-minimum-degree.json) records the discriminants and the three nonzero leading coefficients. This classification concerns polynomial root selectors at all common minor zeros. It does not assert the existence of a four-point Bose line at any of these parameters.
