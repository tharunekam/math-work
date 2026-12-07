# Complete exclusion on the signed half-pair-sum j=1024 at 8782

Suppose three odd integers x,y,z satisfy F(x)+F(y)+F(z)=210768 with F(h)=h³−h and x+y=2048. Write x=1024+r, y=1024−r. Then r is odd, and X=−6z, Y=1152r defines an integral point Q on the minimal elliptic curve
```
E: Y²=X³−36X−463810499712.
```
In particular v₂(Y)=7. The integral point with even x,y given by (−250,2298,−2297) instead yields P=(13782,−1467648), for which v₂(Y)=8. We use this known point to exclude the entire odd integral fiber with no coordinate or denominator cutoff.

The PARI 2-descent gives rank bounds [1,1] when seeded with P. The orders at the two good primes 5 and 11 are 3 and 17. These facts together with good reduction give trivial rational torsion: a torsion prime different from 5 and 11 must divide both orders, while 5 does not divide 17 and 11 does not divide 3. At the good prime 13 the point P reduces to (2,0) of exact order two in a group of order 18. It is not a double there, since 4 does not divide 18. Hence P is not twice any rational point, and its subgroup in the torsion-free rank-one group has finite odd index. The proof does not require knowing the odd part of the index.

At 2 the model is minimal and elllocalred gives [6,−6,[1,0,0,0],4]. The local component index is four, and the nonsingular reduction has two points (O and (1,1)). Write E₆ for the subgroup of formal parameter depth at least six, t=−X/Y. The successive formal-group quotients have order two, hence E(Q₂)/E₆ has order 4·2·2⁵=256. As the global index of P is odd, its reduction generates the whole image of E(Q) in that finite quotient. The explicit duplication formula gives v₂(X(2P))=−12 and v₂(Y(2P))=−18. Consequently 2P∈E₆. Every rational point lies in E₆ or P+E₆.

A finite point in E₆ has negative abscissa valuation, so cannot be the claimed integral Q. Take T=(U,V) in E₆, T≠O, with d=v₂(t)≥6 and h=1/U of valuation 2d. Put w=13782, z₀=−1467648, A=−36, B=−463810499712. The identity 1/t²=U+Ah+Bh² and the addition law give, with W=X(P+T),
```
(W−w)(1−wh)² = 2z₀h/t + (A+3w²)h + (B+z₀²−2w³)h².
```
Here v₂(z₀)=8 and v₂(A+3w²)=3, so all three terms on the right have valuation at least 15 and the multiplier 1−wh is a unit. Thus W≡13782 modulo 32768 for every integral abscissa in P+E₆, including P. Its cubic ordinate square is divisible by 32768, as evaluation at w gives z₀². But (1152r)² is congruent to 16384 modulo 32768 for every odd r. This contradiction excludes j=1024, and also each permutation of the indicated coordinate pair. Other signed sums remain independent.

`gp -f -q fiber.gp` checks the exact arithmetic, unconditional rank input and finite group sizes. `Fiber1024.lean` formalizes the original coordinate substitution, the cleared chord identity, the contradictory congruences and the three finite counts. [PARI elliptic-curve functions](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html). The standard formal-parameter and reduction filtrations are in Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and VII.
