# Restricted projective quartic charts and the early rank optimizers

Neither of the integer prefixes `[0,1,4,26,38]` and `[0,1,4,27,38]` is contained in a normalized projective quartic Singer chart in any characteristic. Both prefixes are valid ordinary B₃ prefixes. The obstruction concerns their use as initial chart data.

Let F be a finite field of order q, E its degree-four extension, and θ an element whose class generates E×/F×. An affine normalization of a chart puts its projective points on a two-dimensional F-plane through 1. If exponent 1 is present, that plane is span(1,θ). The existence of exponent 4 gives θ⁴=aθ+b. Both a and b are nonzero. If a=0 the projective order of θ divides four. If b=0 it divides three. Its actual order is q³+q²+q+1. Also θ has degree four since its projective order is greater than q+1.

Coordinates of θⁿ in the basis 1,θ,θ²,θ³ now come from the quotient by X⁴−aX−b. To belong to the chart both the θ² and θ³ coefficients must vanish. Put X=a⁴, Y=b³ and define

    f(X,Y)=X²+35XY+Y²,
    g(X,Y)=X³+165X²Y+210XY²+Y³,
    h(X,Y)=55X²+252XY+9Y².

Multiplication by θ updates (v₀,v₁,v₂,v₃) to (bv₃,v₀+av₃,v₁,v₂). This recurrence gives the θ² coefficient at exponent 26 and the θ³ coefficient at exponent 27 both equal to f. At exponent 38 the coefficients are g and ab²h. Thus either prefix forces f=g=h=0.

For every commutative ring one has Y²(4341X+129Y)=(X+130Y)f−g and Y(1673X+46Y)=55f−h. For all integers c,d,

    d²f−(dX+cY)(dX+(35d−c)Y)=(c²−35cd+d²)Y².

Multiplying by Y² and using (c,d)=(129,4341),(46,1673) shows that both −738693Y⁴ and 107515Y⁴ vanish. The integer identity 39298(−738693)+270001(107515)=1 gives Y⁴=0, contradicting b≠0 in a field. No assumption on the characteristic was used.

## All possibilities for the fourth rank through 64

For n≥4 the remainder of Xⁿ modulo X⁴−aX−b is a times the remainder for n−3 plus b times that for n−4. In its coefficient at Xᵏ every monomial aⁱbʲ satisfies 3i+4j=n−k. Removing the first monomial leaves a polynomial in z=a⁴/b³. For every B₃-compatible [0,1,4,r] with 5≤r≤64, both normalized coordinate polynomials must vanish at z. There are 52 candidates, exactly r=13 through 64. Every one has a nonzero integer elimination value in the attached exact table. Consequently in characteristic zero no such fourth rank is possible with θ of degree four and a,b nonzero. In finite characteristic, the prime must divide the integer in the row for r. These prime divisors are necessary conditions.

For positive polynomial degrees the elimination value is the absolute Sylvester determinant. If one polynomial is a constant c, its absolute value to the degree of the other suffices. If both are constants, their gcd suffices. The attached program also handles a missing coordinate identically zero. For r=26 the value is 3933=3²·19·23. For r=27 the value is 8511. For r=38 it is 2493777779, coprime to both of the former values. The ring identity above proves this particular incompatibility without the determinant calculation.

Run `node verify_quartic_chart_resultants.mjs` to reproduce every polynomial and elimination value using exact integer arithmetic. `QuarticChartResultant.lean` contains the homogeneous identity, the remainder recurrence and its evaluation theorem, the explicit three coefficients, and the joint exclusion. Its pinned-kernel check is pending.
