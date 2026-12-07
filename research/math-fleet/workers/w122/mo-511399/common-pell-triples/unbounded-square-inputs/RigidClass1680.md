# Exactly one positive model in the rational isogeny class of (1,161,1680)

The primitive triple (1,161,1680) is the only primitive positive three-factor model in its rational isogeny class that has a positive integral input. Its full list is

| x | Positive square root of (1+x)(1+161x)(1+1680x) |
|---:|---:|
| 1 | 738 |
| 3 | 3124 |
| 17 | 37518 |
| 120 | 686521 |

The source chart arises from the two-mark identity with h=1, H=3, m=2, k=8, giving c=161. Choosing b=1680 makes 1+bh=41² and 1+bH=71². The remaining two inputs appeared in a rational-point group search. This source is absent from the pinned 381-model two-saturation corpus and the 457-model secant corpus. The calculation below determines every rational origin at every height on the entire isogeny class. As usual, coefficients with common factor u take precisely those positive inputs x for which ux is a mark in the primitive list. [Source models](../../pell-secant-orbits/source-models.json)

## Split descent and isogenies

Use Y²=X(X−p)(X−q), with p=268800=2⁹·3·5²·7, q=270319=7·23²·73, q−p=1519=7²·31. The following affine points form a free basis, modulo the four rational points of order dividing two.

| X | Y |
|---:|---:|
| 245280 | 12018720 |
| 25760 | 39129440 |
| 268275 | 536550 |

The split descent at infinity and the primes 2,3,5,7,23,31,73 gives rank upper bound three. The Kummer images of the three points and the branches 0,p span 32 classes. Thus the subgroup has full rank and odd index. Respective good reductions at 11,13,17,29 have group orders 16,16,24,36, with gcd four. Rational torsion is exactly the four branch points including infinity.

Both endpoint products pq and q(q−p) are nonsquares, and the middle product is negative. Every immediate 2-isogenous neighbor has just one rational cyclic 2-edge, the dual. A rational odd prime ℓ-isogeny at the split vertex would compose with distinct 2-directions on opposite sides to give a rational cyclic 4ℓ-isogeny, forcing ℓ=3 by the rational cyclic-isogeny classification. Frobenius at 11 has characteristic discriminant −28, a nonsquare modulo 3, excluding even this possibility. Odd lines transport through 2-isogenies. There is therefore a unique split vertex in the rational isogeny class. [Cyclic-isogeny classification, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

## Saturation with the triple root collision at 7

Write the reduced duplication forms in affine notation as N=(X²−pq)² and D=4X(X−p)(X−q). For the local calculation at 7 set p=7P and q=7Q, where P and Q are units with v₇(P−Q)=1. A negative valuation of X persists with zero homogeneous common factor, and a unit X has zero common factor and doubles to a unit. For v₇(X)=t≥2, N has valuation 4, D has valuation t+2, and the doubled abscissa has valuation 2−t≤0. For t=1 write X=7u. The residue of u must equal P≡Q mod 7 because otherwise the cubic has odd valuation three. Put r=v₇(u−P), s=v₇(u−Q). Their minimum is one and 3+r+s is even, so one equals one and the other is even and at least two. The identity u²−PQ=u(u−P)+P(u−Q) now gives valuation one. Thus v₇(N)=6 and v₇(D)=3+r+s, giving v₇(X(2R))=3−r−s≤0. Torsion branches play no role in the lower bound for nonzero free vectors. The 7-adic common factor on every later doubling vanishes.

At each other odd bad prime exactly two roots collide and their distance has valuation s≤2. The truncated valuation t of distance to the branch changes under doubling to min(2t,2s−2t). After two doublings it is zero. At 2 one root is odd and v₂(p)=9, so numerator valuation for an even numerator with t=v₂(X)>0 is 2min(2t,9), at most 18; there is no possible tie 2t=9. Units and negative valuations have no common factor. Thus the full discounted finite-place height correction on 4R is at most 3 log 2. Over the reals X(4R)≥q and the archimedean cost is at most log(q/(q−p))/3 by the duplication formula. Consequently

    16 ĥ(R) ≥ (log q)/6 + log(q−p)/3 − 3 log 2 > 16/7.

The strict inequality follows by integer exponentiation using e<2719/1000. For the three generators, the numerator bit lengths after four doublings are 493,522,1383. The height upper bounds 0.668,0.707,1.873 follow from these bit lengths times log(2)/512. Disjoint radius 1/(2√7) balls in the full height lattice and Hadamard's inequality bound the index by 34. The certificate contains three independent reduction constraints at each of the ten odd primes through 31, ruling out every odd divisor of an index of that size. The basis is complete. [Height and saturation framework](../six-four-input-split-classes/SixCompleteClasses.md)

## All rational origins

The full rank-three elliptic-logarithm verifier bounds the least eigenvalue of the height Gram matrix below by 0.398, and reduces the coefficient cap from 67 to 19. Of 29660 oriented coefficient words, it prunes 29381; 1115 finite torsion translations leave eighteen destination coordinates. The original terminal sieve examines all 10011 origins and returns precisely the table, with normalized origin 38640.

An independent exact divisor enumeration uses the coprime differences p′=38400, q′=38617 and the scale g=7. For each normalized destination n/d and j=1+ax≥2, set D=n−p′dj. Then j(n−p′d)/D and j(n−q′d)/(n−q′dj) must be positive integers. The first divisibility forces D to divide n(n−p′d). Exhaust its positive divisors, reconstruct j, test both ratios and their square product, then take the gcd of the three ratios minus one to recover x. For the reduced origin h/k=n/(dj), the twist test is that g³h(h−p′k)(h−q′k)k is a square. All eighteen factor products are checked, as is the primality of every listed base. The 60645 divisor tests give the identical four marks with their coefficient words and torsion translates. Run `node verify-class.mjs` for both independent origin enumerations, the full rank and saturation computation, and the exact stored certificates. [Certificate](class-1-161-1680.json)
