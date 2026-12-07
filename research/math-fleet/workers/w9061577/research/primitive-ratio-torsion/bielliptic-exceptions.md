# Finitely many exceptional ratios over the rationals

Fix D=299856261311. Every possible rational 2-torsion exception gives a rational point of one fixed genus-three curve, independently of the diagonal rank calculation or the congruence sieve.

For a normalized order-two abscissa w and moment q=A/B³ one has w³+(1−3w)q−Dq²=0. Define X=Dw, Y=D²q and S=D(u−v)/(u+v). The identities u³+v³=(u+v)(u²−uv+v²) and 4q−1=3((u−v)/(u+v))² give

    E₂: Y²+3XY−DY=X³,        3S²=4Y−D².

The Weierstrass discriminant of E₂ is −27D³(D+1), hence this is a smooth elliptic base. On E₂, Y has exactly one pole, of order three at O. At Y₀=D²/4, the three abscissas are roots of X³−3Y₀X−Y₀(Y₀−D). The discriminant equals 27Y₀²(4Y₀−(Y₀−D)²)=27Y₀²D³(8−D)/16, which is nonzero. Thus 4Y−D² has exactly three simple zeros and one pole of odd order. In particular it is not a square over the algebraic closure in the function field of E₂. The smooth projective model of the degree-two cover is geometrically connected, ramifies at four distinct points, and has genus three by Riemann–Hurwitz. An affine plane model is

    16X³=(D²+3S²)(D²+3S²+12X−4D).

Faltings' theorem makes its set of rational points finite. For a positive ratio, |S|<D and u/v=(D+S)/(D−S). Each rational value of u/v has exactly one representative by coprime positive integers. Hence only finitely many primitive positive ratios can give rational 2-torsion at all. For positive odd ratios the separate results excluding odd torsion show that all but finitely many Jacobians are torsion-free. Every possible exception already violates integral local solubility at five, and diagonal-height.md gives a uniform lower bound on its height. This finiteness argument gives neither an explicit upper height for all exceptions nor a list.

The covering and discriminant identities are recorded as Lean statements in RatioExceptionalCurve.lean. For the finiteness theorem see [Stoll, *Determining the rational points on a curve of genus 2 and Mordell–Weil rank 1*, §1](https://www.mathe2.uni-bayreuth.de/stoll/papers/rank1.pdf), citing Faltings' proof of Mordell's conjecture.

## Signed ratios from an integer solution

The local torsion argument, the finite exceptional-locus statement, and the explicit height bound extend to primitive nonzero **signed** odd u,v with u+v≠0. Simultaneously negate u,v if necessary to arrange B>0, and then also negate the common affine variable X in the ratio equation so AX³−BX is unchanged. Then C=u²−uv+v²>0 and A=BC>0, so the integers k,h in the preceding proofs are positive. Every valuation and finite reduction is unchanged by allowing uv<0. Fermat's theorem rules out u³+v³=k³ also for nonzero signed u,v,k, since moving a negative cube to the other side gives the usual positive form. The original height estimate k³≤2H³/D still holds with H=max(|u|,|v|). In the genus-three argument the inverse ratio formula requires only S≠D, which follows from v≠0. In particular the upper inequality q<1 for positive u,v is not used by either obstruction.

For any hypothetical integral triple of odd coordinates satisfying Σ(z³−z)=210768, choose any two coordinates, divide by their positive gcd to form u,v, and use the common gcd and the negated third coordinate for X,Y in the integral ratio equation. A pair of opposite equal coordinates would force the remaining z³−z=210768, impossible already modulo 5. Hence all three ratio equations are nondegenerate and integrally soluble, and each of their Jacobians has trivial rational torsion.

If the three nonzero coordinates are distinct, repetition of any two unordered projective ratios would force a geometric progression. This follows since equality of q for signed r=u/v and r' implies ((r−1)/(r+1))²=((r'−1)/(r'+1))², hence r=r' or r=1/r'. If xz=y², set H=max(|x|,|z|), t=min(|x|,|z|)/H. The endpoints have the same sign, and |Σz³|≥H³(1+t³−t^(3/2))≥3H³/4. Thus |Σ(z³−z)|≥3H³/4−3H, which exceeds 210768 once H≥66. The checked finite height search excludes every smaller integral triple. This argument excludes repeated ratios from a geometric progression; equal-coordinate cases require their own fixed-difference result.

The 65-height endpoint in the progression argument has an independent four-line finite replay. It returns (204,0) under Python 3.

```python
import itertools
rows = [(x,y,z) for x,y,z in itertools.product(range(-65,66,2), repeat=3) if x*z==y*y]
def val(row): return sum(a**3-a for a in row)
print(len(rows), sum(val(r)==210768 for r in rows))
```

The equal-coordinate case has a separate exact exclusion. For the fixed-difference cubic r=0 the Jacobian has rank one and trivial torsion, and all three coefficient classes modulo three die at the good prime 7. The raw and summarized native receipts are in [verification/three-sieve/abs-0-16](../../verification/three-sieve/abs-0-16). Its r=0 curve is exactly 2j³+z³−2j−z−210768=0, the equation with the first two coordinates equal.

Consequently a hypothetical odd integral triple forces three mutually distinct unordered signed projective ratios. All three ratio cubics have a rational point and no rational flex. In the [universal flex proof](../primitive-ratio-flex/universal-no-flex.md) the infinity-chart argument only needs B³−A=3uvB≠0. The remaining 2-adic proof uses the valuation of (u−v)/(u+v), which is likewise unchanged for arbitrary odd signs. The hyperplane class minus three times the rational point gives an element outside three times the Jacobian's rational group. Hence each Jacobian has positive rank, and the local-diagonal theorem above gives trivial torsion.

For completeness, put τ=B³/A=B²/C, so 0<τ≤4 for either sign because 4C−B²=3(u−v)²≥0. The formula j=−110592τ/[16τ²−(32+216N²)τ+(4−27N²)²] puts every such rational j strictly between −10^(−9) and zero for N=210768. In fact the denominator exceeds (4−27N²)²−4(32+216N²)>10^9·4·110592. The difference numerator on 0<τ,σ≤4 is proportional to (τ−σ)((4−27N²)²−16τσ); it vanishes only at equal τ. Distinct unordered ratios have distinct τ by the spread identity, and the [near-zero isogeny theorem](../primitive-ratio-flex/near-zero-isogenies.md) then excludes geometric isogenies between any two of these three Jacobians. Their product has rational rank at least three and trivial rational torsion. This is a necessary condition for the original integral witness.
