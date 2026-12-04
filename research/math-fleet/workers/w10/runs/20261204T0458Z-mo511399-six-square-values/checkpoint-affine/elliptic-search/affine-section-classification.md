# Nonconstant affine polynomial sections of the split family

Fix a rational parameter k with 0 < |k| < 1. Put h=(1+k)/(1−k), b=1+h(u+1), t=k²u−(1−k)² and c=1+b(t+1). Let F(x)=(1+x)(1+bx)(1+cx) in Q[u]. The nonconstant polynomials x of degree one for which F(x) is a square in Q[u] are u and t, together with the following exceptional specializations.

| k | Additional x | Square root, up to sign |
|---|---|---|
| −3/5 | (u−11)/16 | (u−3)(u+5)(3u−23)/1280 |
| 4/5 | (9u+6)/4 | (9u+8)(9u+10)(12u+13)/40 |

To see completeness, write x=r(u−z)−1 with r≠0. At u=z the other factors must include a zero, so b(z)=1 or c(z)=1. This gives z in {−1,−2/(k+1),(k−2)/k}. If 1+bx has two different roots, at least one, v, is different from z. It must cancel with 1+cx, so b(v)=c(v) and v is (1−2k)/k² or (k−1)/(k+1). Each pair z,v fixes r=(b(v)−1)/(b(v)(v−z)). Substitution gives a sextic. Divide by its leading coefficient and fit the coefficients of a monic cubic square from degrees 5,4,3; the three remaining equations are necessary. The polynomial gcds of their numerators, listed in all-linear-sections.json, give only x=u,t in the allowed rational range. A zero b(v) cannot support the common root, and equal v,z is excluded by its selection.

If 1+bx has a double root, z=−1 is impossible. Indeed b(−1)=1 and c(−1)≠1, so the odd root of 1+x stays odd. At the other two z, both quadratic polynomials 1+bx and (1+cx)/(u−z) must have zero discriminant. Their two discriminants are polynomials in r. Eliminating r gives the two resultants, up to a nonzero scalar,

- k³(k−1)(k+1)⁴(5k−4)(5k+3) at z=−2/(k+1).
- k⁸(k−1)²(k+1)⁴(k³+k²+k−1)² at z=(k−2)/k.

The last cubic has no rational root by the rational root test. At the two remaining rational k the unique slope is respectively 9/4 and 1/16. Direct substitution gives the squares in the table.

## Compatibility with the other two split roots

The split construction attempts to use t and the three roots of (v−t)(v+b)²−4(v+1)(bv+1). One root is u. At k=−3/5, the other two roots have discriminant −4(11u²+38u−649)/625. The affine witness is positive only for u>11, when this discriminant is negative.

At k=4/5 the discriminant is 81(801u²+1978u+1321)/625, so integral companion roots require Y²=801u²+1978u+1321 for an integer Y. Integrality of t=(16u−1)/25 and the affine witness is equivalent to u≡86 (mod 100). With U=801u+989 and Z=3|Y| the equation becomes U²−89Z²=−80000. For u>0 both U and Z are positive.

A finite integer check excludes that residue for all positive solutions of the norm equation. Let H=500001, J=53000, so H²−89J²=1. Inverting this positive unit replaces (U,Z) by (HU−89JZ,HZ−JU). Its second coordinate stays positive, and its first coordinate decreases whenever U>0, since Z>U/√89 and H−1<J√89. Every solution is therefore a nonnegative iterate of a positive representative with HU≤89JZ. Squaring gives 89Z²≤80000H², hence Z≤14,990,663. The direct integer-square enumeration in exceptional_linear_pell.py finds 30 representatives. All 30 orbits modulo 80100 return to their initial residue in 1068 iterations, because the unit matrix is invertible. Among the resulting residues, 4005 satisfy U≡989 modulo 801 and Z≡0 modulo 3. Of those, 801 make t integral and 534 make the affine witness integral. None make both integral. The modulus retains u modulo 100 wherever u=(U−989)/801 is an integer. The full representative and period data are in exceptional-linear-pell.json.

This classifies extras of degree exactly one on this parameterized family. The two resulting exceptional sections cannot accompany the complete four-witness split. The original six-witness existence question remains open in this work.
