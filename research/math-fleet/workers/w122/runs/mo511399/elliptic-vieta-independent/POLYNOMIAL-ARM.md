# All polynomial coefficient formulas for a mark on the first Vieta arm

Let X be an indeterminate and let b∈ℚ[X] be nonconstant with positive leading coefficient. Then

    (1+X)(1+bX)(1+(b−1)²X)

is a square in ℚ(X) if and only if b=X+3 or b=4X+4. This classifies polynomial coefficient formulas for which the mark itself is X. The theorem allows isolated square values and additional marks with other parameterizations.

## Square classes

Set f=X²+3X+1, P=1+bX and Q=1+(b−1)²X. The identity XQ−f=P(Xb−2X−1) shows that every common irreducible divisor of P and Q divides f. The polynomial f is irreducible over ℚ by its discriminant 5. Unique factorization and the square assumption show that odd-exponent irreducibles of P or Q come only from f and X+1. The multiplicities of f in P and Q have the same parity. Exactly one of P and Q has odd multiplicity at X+1. Since deg Q is odd, that factor occurs to odd multiplicity in Q. All three displayed factors have value 1 at X=0. Absorbing rational square constants into W and V therefore gives

    P=dW²,     Q=(X+1)dV²,     d∈{1,f},     W,V∈ℚ[X].

## Polynomial Pell equation

Write U=b−1, D=X(X+1)d and α=XU+V√D. Then α has norm −X in R=ℚ[X,√D]. For d=1 choose U₀=1, and for d=f choose U₀=X+2. In both cases 1+XU₀²=(X+1)d. It follows that α₀=XU₀+√D has norm −X. The quotient α/α₀ belongs to R since X divides both D and the polynomial part of α. It has norm 1.

The unit ε=α₀²/X=(1+2XU₀²)+2U₀√D generates all norm-one units up to sign. To see this, expand √D as the Laurent series at infinity with positive leading coefficient. The degree of a unit in this expansion defines a homomorphism to ℤ. A norm-one unit of degree zero and its conjugate are bounded at infinity, so its polynomial part is constant. The norm equation then forces the unit to be ±1. For a nonconstant norm-one unit p+q√D, one of the conjugate expansions has positive degree deg p=deg q+deg(D)/2. The image contains deg ε=1 when d=1, or deg ε=3 when d=f. In the quartic case the image cannot contain 1, since every nonconstant unit or its conjugate has positive degree at least two. In each case deg ε generates the image.

Thus α=±α₀εʲ for some integer j. Multiplication by −1 and conjugation show that the possible polynomial parts XU have the forms ±Aₙ where Aₙ is the polynomial part of α₀εⁿ and n≥0. Indeed the conjugate of α₀ is −α₀ε⁻¹. At positive real X the coefficients in the fixed basis of α₀ and ε have positive leading terms. Hence Aₙ/X has positive leading coefficient for all n. The hypothesis on nonconstant b rules out U=−Aₙ/X.

## Sign obstruction

Take X≤0 with 0≤√(−X)U₀≤1 and choose θ∈[0,π/2] so that sin θ=√(−X)U₀. Because (X+1)d=1+XU₀², the quantity β=√((X+1)d)+√X U₀ equals cos θ+i sin θ for the choice √X=i√(−X). We have α₀=√X β, ε=β². Replacing √D by −√D in α₀εⁿ gives −√X times the complex conjugate of β^(2n+1). Taking the polynomial part yields

    P=1+X+Aₙ=1+X−√(−X) sin((2n+1)θ).

For d=1 put X=−sin²θ. If n is even, θ=π/2 gives P=−1. If n is odd and at least three, take θ=π/2−π/(2n+1). Here sin((2n+1)θ)=1 and θ>π/3, so P=cos²θ−sin θ<0. Either value contradicts P=W². The remaining n=1 gives U=4X+3 and b=4X+4.

For d=f take X∈[−2,−1]. The continuous function √(−X)(X+2) takes the endpoint values 0 and 1. For every n≥1 it therefore realizes θ=3π/(2(2n+1)), at which sin((2n+1)θ)=−1. Throughout this interval f<0 and 1+X+√(−X)>0, contradicting P=fW². With n=0 we have U=X+2, giving b=X+3.

For b=X+3 the square root of the original product is (X+1)f. For b=4X+4 it is (X+1)(2X+1)(4X+1). Arm.lean checks these identities, the common-factor remainder and Pell norm arithmetic. The unit and sign classification above is on paper. [Lean checks](arm-lean.stdout)

## Formal index recurrence

Recurrence.lean represents powers in the quadratic algebra with z²=k(z+1), writing (1+z)ⁿ=1+kuₙ+vₙz. It proves the Vieta mutation identity for Aₙ=2uₙ+vₙ at all nonnegative indices, along with A₀=0, A₁=1 and the second-order recurrence. This supplies a Lean derivation of the index identity used in the original descent. [Compiler output](recurrence-lean.stdout)

## Finite independent-point search

For the parameter k=b−4, the direct scan covered 1≤k≤32768 and 1≤X≤65536. After removing the two universal marks it performed 5,228,320 exact GMP square tests on modular survivors. Sixteen parameter values produced one additional mark each in this box. For each such curve, the group search used every iP+jQ, with |i|,|j|≤8, and all four rational 2-torsion translates. Here P=(0,1) and Q is the additional marked point. The search verified every positive integral abscissa against the cubic in exact rational arithmetic and found no further marks. [Direct scan](first-arm-extra.tsv) · [Group results](first-arm-group.json)

```sh
g++ -O3 -std=c++17 first_arm_search.cpp -lgmpxx -lgmp -o first-arm
./first-arm 1 32768 65536 > first-arm-extra.tsv
python3 extra_group.py
lean Arm.lean
```
