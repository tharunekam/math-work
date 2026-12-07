# Which signed total planes for 8782 have integral points at every prime?

Let N=210768. For a **signed** integer T, consider x+y+z=T and x³+y³+z³=T+N. The local condition at 2 includes x,y,z odd. At every other prime it only requires integral p-adic coordinates. Write K(T)=9N+9T−T³. The simultaneous local criterion is exactly the conjunction of the four rows below.

| Prime | Necessary and sufficient condition |
|---|---|
| 2 | T is odd, and either T≡7 or 9 mod 16, or K(T) has odd 2-adic valuation at least 5, or K(T)=0 |
| 3 | T modulo 27 is in {0,1,2,3,4,5,6,10,11,12,13,14,19,20,21,22,23} |
| 5 | T modulo 5 lies in {0,1,2} |
| 7 | T is nonzero modulo 7 |

Every prime p≥11 admits an integral p-adic point for every T. A real point also exists for every T. The set of signed totals passing the table has natural density 17/252 among all integers and 17/126 among odd integers. A rational integral solution to the target must lie on one of these planes. Solving each prime separately does not produce such an integral solution.

## Odd primes

For p=3,5,7 eliminate z by z=T−x−y, and put F_T=x³+y³+z³−T−N. Its two derivatives are 3(x²−z²), 3(y²−z²). An empty residue search modulo p^k obstructs a lift. A solution where either derivative has valuation v with 2v<k lifts in that one variable by Hensel's lemma. It lifts for every p-adic T in the reported residue class, since varying T in that class preserves the congruence and the derivative's valuation. Exhausting all pairs modulo 27 gives ten empty total classes and fifteen immediate lifts. For the additional classes 0 and 6 mod 27, all eighteen subresidues mod 243 admit Hensel witnesses. The analogous complete tests at 5 and 7 use precision one. The full coordinate and derivative witnesses appear in `receipt.json`.

For p≥11 let C=(T³−T−N)/24 in the p-adic integers. Use the three pair semisums U,V,W with U+V+W=T, UVW=C. From a point construct the original coordinates T−2U,T−2V,T−2W. The projective closure of UV(T−U−V)=C has three distinct smooth points at infinity, with directions U=0, V=0, U+V=0. When C≠0 and T³≠27C in the residue field, there are no singular affine points: the derivatives V(W−U), U(W−V) would force U=V=W. Thus the smooth plane cubic has genus one and a rational point at infinity. Hasse's bound gives at least p+1−2√p>3 rational points, so at least one smooth affine point lifts. When C=0, take U=0 and V different from 0 and T; the U derivative is nonzero. When T³=27C≠0, put w=T/3 and take (U,V,W)=w(−1/2,−1/2,4); the U derivative is nonzero since p≥11. Over the reals choose U of sign opposite C to make the quadratic for V,W have positive discriminant. For C=0 there is an immediate real point.

## The dyadic class

Assume T odd and put x=T/3+s, y=T/3+t, z=T/3−s−t over the 2-adic integers. Odd coordinates mean s,t are even. Direct expansion gives K(T)=18T(s²+st+t²)−27st(s+t). If s=t=0 the condition is K(T)=0, which also suffices. Otherwise set r=min(v₂(s),v₂(t))≥1 and s=2ʳa, t=2ʳb. At least one of a,b is odd, so a²+ab+b² is odd and ab(a+b) is even. The first term has exact valuation 2r+1; the second is divisible by 2^(3r+1). Therefore v₂(K)=2r+1.

For r≥2 every K of that valuation occurs. Divide the identity by 2^(2r+1), set a=1 and vary b. The right side becomes 9T(1+b+b²)−27·2^(r−1)b(1+b). Its value is odd at b=0 and its derivative in b is odd. Hensel's lemma represents the prescribed odd quotient. For r=1 the normalized expression is 9T(a²+ab+b²)−27ab(a+b). Exhausting odd T and primitive a,b modulo 8 shows that its value is congruent to T mod 4 and that each odd value modulo 8 with this property has a representative with one derivative of valuation 1. Hensel lifts all those values. Testing the eight odd total residues mod 16 gives exactly 7 and 9 for v₂(K)=3 and K/8≡T mod 4. Changing T by 16 preserves K mod 32 since the derivative 9−3T² is even at odd T.

## Density

Among the odd total residues modulo 32, the four roots of K≡0 are 5,11,21,27. For odd T, v₂(K′(T))=1. For k≥5, adding 2^(k−1) preserves the value of K modulo 2^k and changes its value by exactly 2^k modulo 2^(k+1). Thus the roots mod 2^k come in pairs under this shift. Exactly one residue from each pair lifts, and it has both lifts modulo 2^(k+1). There are four roots at every precision k≥5. The density of v₂(K)=k is consequently 2^(1−k) there. The union of the odd valuations k≥5 has density 1/12. The r=1 cases add 2/16, giving dyadic density 5/24. The tail v₂(K)≥k has density 4/2^k tending to zero. The Chinese remainder theorem now gives (5/24)(17/27)(3/5)(6/7)=17/252. The odd-integer density is twice this number.

Run `node research/total-local/fixed-total-local.mjs` from the worker directory. The output reproduces `receipt.json` and includes all exceptional small-prime Hensel witnesses. The theorem concerns integral local points, a family-wide necessary condition for the original existential.

[Hasse's theorem, MIT 18.783](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/resources/mit18_783s21_notes7/) · [Hensel lifting and p-adic arithmetic, MIT 18.782](https://math.mit.edu/~roed/courses/18.782/lectures.html).
