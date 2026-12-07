# Four and only four recurring rational inputs on a Fibonacci–Pell pencil

Let w²−5v²=4 with v,w positive odd integers, h=(v²−1)/2 and c=25h²+35h+11. Exactly four fixed rational functions of (v,w) yield a positive integral x with square product (1+x)(1+2x)(1+cx) at infinitely many such pairs:

    4,  h,  5h+4,  (c−3)/2.

For h>4 the four inputs are distinct. The conic has generic Mordell–Weil rank four. The theorem includes rational formulas whose square roots were originally known only at individual integer points.

| v | w | h | c | Positive inputs |
|---:|---:|---:|---:|---|
| 21 | 47 | 220 | 1217711 | 4,220,1104,608854 |
| 55 | 123 | 1512 | 57206531 | 4,1512,7564,28603264 |
| 377 | 843 | 71064 | 126254789651 | 4,71064,355324,63127394824 |
| 987 | 2207 | 487084 | 5931287624351 | 4,487084,2435424,2965643812174 |

The first three triples occur in the 457-model record list. The last lies outside that list. Multiplication of (w+v√5)/2 by (3+√5)/2 generates all the positive norm-one solutions from 1; infinitely many have v odd. [Recorded source models](../../pell-secant-orbits/source-models.json)

## Rank and the full group

Set A=2h+1 and B=10h+9. In Q(h), these represent independent square classes with square roots v,w on the rational conic. For the representatives P₀,P₁,P₂,P₃ the table gives the target abscissa and ordinate as √d times the listed factor.

| x | d | Factor |
|---|---|---|
| 0 | 1 | 1 |
| h | A | (h+1)(5h+1) |
| 5h+4 | B | 5(h+1)(5h+3) |
| 4 | AB | 15 |

The regular input (c−3)/2 arises from translating P₀ by the right branch. At h=4 the split roots obtained from X=2c(1+x),Y=2cy are 0,551,1100. Good-reduction orders 12 at 7 and 20 at 13 imply torsion exactly E[2]. All the representatives have nonzero ordinate. Distinct Galois characters show that the four points are independent.

Use t=(w−3)/(v−1), D=5−t² and H=2t(3−t)(3t−5). Then v=(−t²+6t−5)/D, w=(3t²−10t+15)/D and h=H/D². Write F=25H²+35HD²+11D⁴. The split integral function-field roots are 0,F,2(F−D⁴). The three differences have primitive irreducible factor degrees (4,4), (2,2,2,2) and (8); the contents are 1,20,1. At t=8/5 the square classes of every nonconstant square-free divisor of a product of two differences stay nonsquare. The verifier factors in Q[t] and checks this condition over Q modulo all constant factors, using exact rational arithmetic. The specialized integral roots are 0,87212651,146733620. Two-descent, including the real place, gives rank at most four using the finite primes 2,3,5,11,29,109,211,859,7699,7879,11069. The root ratio varies with h, and the Gusić–Tadić specialization is injective, proving rank exactly four. [Specialization criterion](https://arxiv.org/abs/1409.7189)

Over Q(h) each character twist has rank one. The untwisted surface has six I₂ fibers at the simple roots of c(c−1)(c−2), good reduction at infinity, and Euler characteristic one. Twisting by A or B adds two I₀* fibers; twisting by AB adds I₀* at its two finite zeros. These three surfaces have Euler characteristic two. For twist factor d the representative has polynomial X_d=2dc(1+x). The finite nodes occur at X_d=0 for c=0,1 and X_d=dc for c=2. The nonidentity I₂ counts are 2,3,3,2; the nonidentity I₀* counts are 0,1,1,2. All four representatives have zero intersection with the zero section. The respective Shioda heights are 1,3/2,3/2,1. Every height lies in (1/2)Z by the fiber types, proving primitivity in the four character twists. [Elliptic surface height pairing](https://arxiv.org/abs/0907.0298)

For X and X−c the four Kummer pairs are (2c,c), (2c(h+1),c), (10c(h+1),c), (10c,c). Each column has square product. A rational half R of the sum of the four points therefore exists. Factoring the two global Kummer coordinates over Q(t) for the two branch generators, P₀,P₁,P₂,R gives six independent classes. For any point Q the sum of its four signed character traces is 4Q. Since the trace points belong to their primitive twists, the quotient by this displayed full-rank subgroup has exponent dividing four. Its two-saturation gives equality. Relative to the orthogonal Pᵢ, the full free lattice is Z⁴ and its translate by (1/2,1/2,1/2,1/2).

## Regular sections on the conic

A rational function x taking integral values at infinitely many integral Pell pairs must be regular on the affine conic: an additional finite pole alongside the two points at infinity gives three deleted points and Siegel finiteness. At either infinity the minimal split coordinates are X/h²,Y/h³. The fiber has roots 0,25,50. P₃ reduces to (250,±1500√5), corresponding after scaling to (10,±12√5) on Y²=X(X−1)(X−2). On the rational twist of roots 0,5,10 this gives (50,±300). Its good reduction at 3 has order four and the rational branch group already has order four. Thus this reduction of P₃ is nontorsion.

At each infinity P₀ specializes to the right branch, and P₁,P₂ specialize to O. If the coefficient of P₃ in a section Q is nonzero, multiplying by four and reducing shows Q cannot meet O at either infinity. A regular target coordinate then stays finite at both, since 2c/h² tends to a nonzero constant. An everywhere regular function on the complete conic is constant. Thus every nonconstant regular abscissa has zero P₃ coefficient; the half-integral coset is excluded.

The degree-four pullback has 24 fibers of type I₂ and Euler characteristic four. For the remaining three integer coordinates a,b,d the orthogonal heights are 4,6,6. The formal parameter −h(1+x)/y for P₁ and P₂ starts respectively with −1/(5v) and −1/(5w); their leading coefficients in 1/v have irrational ratio √5 up to sign. P₀ plus the right branch belongs to the formal group with order two in 1/v. Thus the intersection multiplicity of Q with O at either infinity is at most one if b or d is nonzero, and otherwise at most two. The height is consequently at most 12 in the first case and 16 in the second.

Enumerating integral a,b,d with 4a²+6b²+6d² within these respective bounds leaves eleven sign representatives, including zero. For each the verifier computes the four torsion translates and cancels their exact abscissas. Regularity requires the reduced denominator to be a constant times a power of D and the numerator degree at most the denominator degree. The six surviving functions are −1,−1/2,0,h,5h+4,(c−3)/2.

For a positive constant L, the polynomial 1+Lc can become a square on the biquadratic conic only in one of the four base square classes 1,A,B,AB, up to constants. Its degree excludes the two linear characters. Its discriminant is 25L(5L−4), so the pure-square case requires L=4/5. Comparison with (2h+1)(10h+9) in the product case gives L=4. The marked identity above verifies this positive integer constant.

## Arithmetic square values

As in the companion (1,4) proof, a genuinely new square cover y²=(1+x)(1+2x)(1+cx) yields finitely many integral values unless its geometric ramification is exactly at the two conjugate infinities. With no ramification there one has four deleted points. With ramification at both and any additional finite branch point the normalization has positive genus. A geometrically square function times a rational nonsquare constant contributes only finitely many exceptional points. In the remaining case the function is kDZ² with k rational and Z∈Q(t). [Detailed cover argument](../fixed-one-four-pell-pencil/AllRationalInputsOnConic.md)

For v>1, D(t)=2(3w−5v−4)/(v−1)². Every positive pair is generated by η=(3+√5)/2 since the inverse recurrence ((3w−5v)/2,(3v−w)/2) decreases positive v down to 0. Write ηᵐ=(U+V√5)/2. At index 2m the numerator 2(3w−5v−4) equals (U−5V)². At index 2m+1 it equals 20V². Hence only D and 5D need examination up to rational squares.

For D the choice t=−1/3 gives specialized roots 0,24676069,48063730. For 5D the choice t=−5/8 gives 0,82978025449,164526202300. In both cases the same injectivity criterion holds, adding D to the possible irreducible factors. The verifier checks the specialized factor square classes and split two-descent gives rank zero in each case. The first specialized curve has good point counts 12 at 7 and 16 at 17; the second has order four at 7. Both generic rational torsion groups therefore consist solely of the branches. This excludes the remaining nonbranch square covers and completes the arithmetic classification.

Run `python verify-conic.py` and `node verify-ranks.mjs` from this directory to replay the full lattice, the section sieve and the three specialized rank bounds.
