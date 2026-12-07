# Prime dominance for modular logarithms and mixed multiplicative characters

The sharp uniform bound from *SharpCompositeMomentCharts.md* holds for a more general integer encoding. At modulus Q evaluate scalar integer polynomials at t mod Q. For each of a fixed number d of output coordinates, take either an additive character of an additive evaluation or a multiplicative character of a unit evaluation (the selected parameters avoid nonunits whenever needed). A character here is a homomorphism to a finite cyclic group written additively; its period and the homomorphism itself may vary with Q. One coordinate may also be the sum of finitely many such character values with the same period. Take least nonnegative representatives of the d cyclic outputs and apply arbitrary fixed integer linear weights to form the actual sites. If n distinct sites on this chart form ordinary B₃, then
```
n ≤ C_d (Q^(2/3) + P⁺(Q)).
```
The bound is independent of the degrees, the periods, the characters and the number of evaluation factors inside a coordinate. It also applies to quotients of polynomials on units. In particular a nested chain of residue moduli cannot produce a positive critical fraction by substituting discrete logarithms into the polynomial coordinates. Over a prime the three logarithms of distinct shifted nonzero linear factors can produce linear-size true B₃ rows, as in *SixTransverseProgressionMatchings.md*. The order Q of a nonprime finite field and the composite ring ℤ/Q are different here.

## CRT splitting is preserved by characters

For Q=uv with gcd(u,v)=1, polynomial values split into their mod-u and mod-v evaluations. The additive group, and separately the unit group, of the CRT product is a direct product. Any homomorphism from it to a cyclic group splits into the sum of its restrictions to the two factors. This remains so on adding characters. Thus the j-th output modulo its own period Lⱼ is the sum of a function of t mod u and a function of t mod v. Choosing the two local least residues makes the combined least residue their integer sum minus Lⱼ times a bit. Coloring by the d carry bits gives the same constant-carry C₄,C₆-free graph used for polynomial outputs. Its precise site-label exclusion is formalized in *CarryColoredCycles.lean*. If P⁺ or the coprime factor splitting already yields the two-thirds bound, the previous proof applies unchanged.

## Shared signed Taylor data for the repeated prime block

It remains to control an unbalanced dominant P=pᵏ, k≥2 and W=Q/P. Set e=ceil(k/3); then 2e≤k≤3e. In a fixed pᵉ-class write t=t₀+pᵉx. For three local parameters x,y,z define
```
T₁=x+y−z mod p^(k−e),       T₂=xy−z(x+y)+z² mod p^(k−2e).
```
These have at most p^(2k−3e) joint values. For additive polynomial evaluations, the signed output f(x)+f(y)−f(z), with the fixed base and scaling implicit, depends modulo P only on T₁,T₂ by its Taylor expansion and x²+y²−z²=T₁²−2T₂ (interpreting the latter expression at the required precision).

For a unit polynomial evaluation write the local expansion
```
f(t₀+pᵉx)=f₀(1+pᵉ A x+p^(2e) Bx²) mod P .
```
The coefficients are integral modulo P; the inversion of f₀ is legitimate. Multiplying the two numerator evaluations and dividing by the third gives
```
f(x)f(y)/f(z) =
f₀ [1 + pᵉ A T₁ + p^(2e){B(T₁²−2T₂)+A² T₂}] mod P.
```
This follows by multiplying the truncated inverse 1−pᵉAz+p^(2e)(A²−B)z². Terms of degree three in pᵉ vanish. The identity uses no division by two and includes the prime two. Unit rational functions have precisely such Taylor expansions by a truncated geometric series. Applying a multiplicative character to this signed product determines the corresponding additive signed character value; the additive case is immediate from additivity.

Now take three actual site parameters in this pᵉ-class, with the subtracted one and the second positive one equal mod W. In every CRT character their W contributions cancel except that of the first positive parameter. Hence the entire signed output vector across all coordinates has at most W p^(2k−3e) possibilities modulo its output periods. Lifting the signed residues in each coordinate to actual differences of three least representatives costs at most 3^d. The bound for proper signed triples, the class-occupancy Cauchy bound, and the global two-thirds estimate now follow verbatim from *SharpCompositeMomentCharts.md*.

The local calculation is more generally valid for a commutative group with integral formal coordinates at the identity on the residue disk. Its quadratic formal law has the form X+Y+H(X,Y) to second order, with H bilinear. A scalar curve with local expansion A pᵉx+B p^(2e)x² then has signed group combination A pᵉT₁ + p^(2e)[B(T₁²−2T₂)+H(A,A)T₂]. Whenever a particular family supplies such disk charts, CRT product functoriality, and cyclic output characters, the same argument applies. These are explicit hypotheses; the additive and multiplicative cases above establish them directly.

