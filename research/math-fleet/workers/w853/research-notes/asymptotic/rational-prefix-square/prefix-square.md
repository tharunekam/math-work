# An elementary rational bound for the squared prefix sum

Let f permute 1,…,n−1, δ_d=f(d)−d, L=Σδ_d², and P_d=Σ_{j≤d}δ_j. Every order satisfies
```
Σ_d P_d² ≤ (221/1000)L^(5/3) + L/6.
```
This is the full numerical premise used by the W853 small-displacement estimates. The proof below uses a polynomial on a unit interval and finite piecewise-polynomial calculus.

### A rational interval inequality

Put y=x(1−x), h=y+y²+(9/25)y³, λ=49/5. The polynomial is positive on (0,1) and has simple zeros at both endpoints. Differentiating gives
```
−h″−λh = y/25 + y²(1−441y/125) ≥ 0
```
since 0≤y≤1/4. If F is a continuously differentiable, piecewise polynomial function on [0,1] with F(0)=F(1)=0, then
```
(F′)² + (h″/h)F² = h² ((F/h)′)² + ((h′/h)F²)′.
```
The quotient F/h extends smoothly along each of the two endpoint polynomial pieces because both the numerator and denominator vanish and h has a simple zero. The last term integrates to zero, with the boundary evaluations zero and the interior terms cancelling across pieces. Therefore ∫(F′)²≥λ∫F². For a continuous piecewise linear function q, use F(x)=∫₀ˣ(q−mean q). Integration by parts and Cauchy give
```
∫(q−mean q)² = −∫Fq′ ≤ (∫F²)^(1/2)(∫q′²)^(1/2).
```
Either the left side is zero or division by its square root yields ∫(q−mean q)²≤λ⁻¹∫q′². On an interval of length ℓ the right side has the extra factor ℓ².

### Splitting at a median

Let p≥0 be an arbitrary continuous compactly supported piecewise linear function, M=∫p, E=∫(p′)², A=∫p². If M or E is zero, p is identically zero. Otherwise there is a median m with ∫_{−∞}^m p=M/2 by continuity and the intermediate value theorem. For any ℓ>0, partition the line into [m+kℓ,m+(k+1)ℓ]. Each interval is wholly on one side of the median and its mass m_k is at most M/2. Only finitely many are nonzero, and Σm_k²≤M²/2. On each interval add the constant-mean part back to the interval inequality and sum:
```
A ≤ M²/(2ℓ) + ℓ²E/λ.
```
Choose ℓ³=λM²/(4E). Direct substitution gives A³≤27 M⁴ E/(16λ). This estimate is also valid for any nonnegative function whose norm, derivative and boundary terms allow the same argument, but the finite piecewise linear case suffices here.

### Discrete identity

The permutation property gives P_d≥0, P_0=P_{n−1}=0, and ΣP_d=L/2: the latter follows from Σδ_d=0 and Σ dδ_d=−L/2. Extend P by zero to all integers and interpolate linearly between adjacent integers. Direct integration of each affine segment gives
```
M=L/2,    E=L,    A=ΣP_d²−L/6.
```
Thus A³≤(135/12544)L⁵. The exact inequality 135·1000³<12544·221³ gives the announced constant. The algebra script independently expands the polynomial barrier and checks that final rational inequality. If the exact interval constant λ=π² is available, the same median argument recovers the sharp one-dimensional Nash constant. The rational λ above is sufficient for every use of .221.
