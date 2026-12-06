# The entire Mordell–Weil group of the seven-section family

For the rational family obtained from three squares in arithmetic progression, the fully split two-isogenous target has

    E(ℚ(t)) = (ℤ/2ℤ)² ⊕ ℤ⁵.

The five marked sections P₁,P₂,P₃,P₄,P₆ are a basis of the free quotient. At the progression (7,13,17), specialization gives an **isomorphism of the entire rational groups**. Thus every rational section on the generic target is an integral combination of the five explicit marks and the rational two-torsion. The result concerns rational functions of the parameter. Individual fibers can have additional points. [Seven marked sections and their two relations](ProgressionFive.md) · [Full saturation and integral classification at 7,13,17](../seven-mark-radii-7-13-17/README.md)

Normalize the middle radius to one and take a=(t²+2t−1)/(1+t²), c=(1+2t−t²)/(1+t²). Set N=t⁴−6t²+1, D=(1+t²)², A=(4N²+D²)², S=16N(4N²−D²)t(1−t²). The previous target, after square scaling and possibly exchanging its last two roots, has the integral function-field model

    y²=x(x−e)(x−f),     e=A−2S,     f=A+2S.

Both e and f are distinct primitive irreducibles of degree sixteen. Each retains degree sixteen modulo three, satisfies t^(3^16)=t modulo the polynomial, and is coprime modulo three to t^(3^8)−t. The third gap f−e is −64 times the product of nine distinct primitive irreducibles, in order

    t, t−1, t+1, t²−3, 3t²−1, t²−4t+1,
    t²−2t−1, t²+2t−1, t²+4t+1.

The quadratic discriminants are 8 or 12. The supplied elementary polynomial program checks the entire factorization and both finite-field irreducibility certificates.

## Function-field two-descent

Use the rational two-Kummer map recording x and x−e modulo squares. At zero factors use the product of the other two differences. The three classes for x, x−e and x−f multiply to a square. In the unique factorization domain ℤ[t], a negative valuation at any prime element of a nonintegral abscissa is even, since all three valuations agree and their sum is even. For a nonnegative valuation, a positive odd valuation at one root must be shared with another root. Thus a coordinate class at each root is supported only on the two incident differences of roots. This argument includes rational prime elements of ℤ[t] as well as primitive irreducible polynomials. The root and infinity cases obey the same support property by the derivative formula. [Split two-descent over ℚ(t)](https://arxiv.org/abs/1211.3851)

Write H₁,…,H₉ for the nine displayed polynomials. The only possible pair of global squareclasses has the form

    b₁ = (−1)^a e^h f^k,
    b₂ = (−1)^b 2^c e^h ∏ Hᵢ^vᵢ.

Indeed the third class has no e factor, forcing the same exponent h in both coordinates. The first class has no factor from the third gap. There are fourteen binary variables in the order a,b,c,h,k,v₁,…,v₉. We impose the local conditions of five smooth rational specializations on this one vector. None of its listed factors vanishes there. Over the local ring at each parameter, specialization commutes with the two-Kummer map: the smooth proper elliptic scheme extends the point, multiplication by two is étale there, and the displayed unit squareclasses specialize by ordinary evaluation. Equivalently one may use the abscissa and the branch derivative rule in the special fiber. Clearing the denominator of the two roots multiplies them by n¹⁶ at t=m/n, a rational square. An odd-degree gap value may similarly be represented by n times its homogenized value.

At t=2/3 both outer gap factors e and f are positive; the first Kummer coordinate on the real curve is positive. Hence a=0. At primes 5 and 41 the two-Kummer image of each tested fiber has order four. The verifier constructs all four classes from local abscissas and the two-torsion points. Its independent necessary character rows are encoded with the fourteen variables in increasing bit order.

| Parameter | Place | Linear row mask |
|---|---:|---:|
| 2/3 | real | 1 |
| 2/3 | 5 | 15324 |
| 1/6 | 5 | 8156 |
| 1/6 | 41 | 3168 |
| 1/2 | 5 | 11388 |
| 1/3 | 5 | 13500 |
| 1/5 | 5 | 540 |

Exact binary elimination gives rank seven. Thus E(ℚ(t))/2E(ℚ(t)) has dimension at most seven. The family is nonisotrivial, so its rational Mordell–Weil group is finitely generated. The full rational two-torsion supplies two dimensions. Five independent marked sections were already proved independent by specializing at t=2/3, giving equality and generic rank five.

## Saturation of the generic basis

At t=2/3 the chosen five marks specialize to a saturated basis and the three nonzero generic branch points specialize to the visible two-torsion. Their images generate the full group of the fiber. The specialization is therefore surjective, and its kernel has rank zero since both groups have rank five. It is injective on torsion: the local formal group in the characteristic-zero parameter has no torsion, since multiplication by n has invertible linear coefficient for every nonzero integer n. Consequently specialization is an isomorphism. Its five named sections and branch points generate the full generic group integrally. [Specialized group certificate](../seven-mark-radii-7-13-17/README.md)

Run `python3 generic-rank-polynomials.py` and `node verify-generic-rank.mjs` here. The specialized basis and the seven-mark construction have separate executable proofs in the linked directories.
