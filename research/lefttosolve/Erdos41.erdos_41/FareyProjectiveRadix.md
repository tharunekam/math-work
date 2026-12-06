# Farey-optimal count tags for the generalized Sidon extension

Let h≥2. The elementary prescribed-prefix B_h peak construction improves from C=h²−h+1 to
```
C* = min_(1≤K≤h−1) [h/(K+1)] min { h(i+j)−ij :
                    1≤i,j≤K, gcd(i,j)=1, i+j>K } .
```
Every 0<c≤(C*)^(−1/h) is an exact normalized upper limit of an infinite B_h row extending any finite prescribed prefix, with lower limit zero. The row can be taken globally maximal inside any density-one host containing the prefix, in the sense of MaximalDensityOneProjectiveExtension.md. In particular at h=3 the coefficient is still 7. At h=5,6,7,8 the new coefficients are 19, 144/5, 37, 49 respectively, in place of 21,31,43,57. As h→∞, C*=3h²/4+O(1).

The optimization is exact for the construction that separates counts using one scalar interval and an optional common high offset. It supplies no upper bound for the unrestricted Sidon extension problem.

## Optimal phase at fixed overlap range

Fix K between 1 and h−1. Normalize scalar digit width to 1, radix to β and count tag to t. For a larger fresh count r and smaller s, write k=r−s. The largest possible residual interval for this k (ignoring vanishing old terms at this normalized scale) is
```
[ k t−(h−k), k t+h ].
```
To avoid the multiples of β in its interior for every k=1,…,K, center the variable at z=t+1/2. The necessary and sufficient conditions are
```
distance(k z, βZ) ≥ h−k/2      (1≤k≤K).
```
At equality one leaves a small integer margin as below. Translate z/β by an integer to lie in [0,1). Feasibility puts it strictly between adjacent fractions a/i<b/j of the Farey sequence of order K, so 1≤i,j≤K, ib−ja=1, i+j>K. Testing i and j gives
```
i z−aβ ≥ h−i/2,             bβ−j z ≥ h−j/2.
```
Multiply by j and i respectively and add to obtain β≥h(i+j)−ij.

Conversely, every coprime i,j≤K with i+j>K occurs as the denominators of such neighbors: choose a,b by the determinant-one equation in [0,i) and (0,j], and every strictly intermediate rational has denominator ≥i+j. Set β=h(i+j)−ij and choose z so both displayed inequalities are equalities. For 1≤k≤K and any integer n the fraction n/k lies outside the open gap. If n/k≤a/i take U=kb−jn≥1 and W=ka−in≥0. Then k=Ui−Wj and
```
kz−nβ = U(iz−aβ)+W(bβ−jz) ≥ h−k/2,
```
because the excess is (U−1)h+W(h−j)≥0. If n/k≥b/j, interchange the two neighbors and the orientation to get nβ−kz≥h−k/2. This proves the exact fixed-K minimum. The actual normalized tag t=(aβ+h)/i−1=a(h−j)+bh−1 is an integer. For k=1 the location inside the gap yields 0≤t≤β−h.

## Integer mixed rows and finite height

Use the same finite field digits p∈[0,R), l∈[0,q−2] as in AllOrderProjectiveRadixExtension.md, and suppose all old entries are at most M. Put
```
W=q+hM+1,    B=β W,    T=t W,    d=h/(K+1)−1,
D=ceil(dR)+1,    x=B(D+p)+T+l.
```
The extra one in D covers interval endpoints at exact equality. For r=s the low residual difference is strictly smaller than B; the previous separate projective and affine uniqueness proofs apply, with the common high offset canceled. For r>s and 1≤k≤K, the residue k t mod β lies in [h−k,β−h]. Since s≤h−k, r≤h, and W>q+hM, the actual low difference kT+Σ_left l−Σ_right l+Σ_left old−Σ_right old lies strictly between consecutive multiples of B. For k>K all new entries lie between BD and B(D+R). Then kD−sR≥k since k≥K+1, s≤h−k and d≥s/k. The larger-count side strictly exceeds the smaller even after its old entries contribute up to hM. These cases establish ordinary mixed B_h.

A lower common high offset than d cannot uniformly separate k=K+1 by disjoint high intervals, up to negligible endpoints: r=h, s=h−K−1 are the worst case. Thus the interval-separation span factor is exactly 1+d. The upper block endpoint is B(D+R)~β(1+d) q^h when q/M→∞. All q entries fit below it. At normalized high-prefix fraction u with 0<u≤1, equidistribution gives q(u+o(1)) entries. The ratio to the full endpoint constant is u((1+d)/(d+u))^(1/h)≤1. For d=0 use the deterministic high B_(h−1) local bound as u→0; for d>0 use monotonicity of the count and equidistribution at any small fixed u. The early gap ensures lower limit zero. Rank thinning prescribes every smaller c and the host and maximality arguments carry over since the rectangle still has positive limiting density in the ambient physical interval.

With K=h−1 alone the high delay is just one cell, so the stronger simultaneous uniform lower logarithmic exponents and all profinite profiles in ProjectiveChartHostSampling.md also persist, with its original bound γ≤1/(h²−h+1) and improved peak up to β^(−1/h). This exponent depends on the scale transition q versus the preceding height, independently of the leading radix constant. For K<h−1 the positive macroscopic high delay changes the available early profile.

## Closed form and the cubic case

Write C₀ for the fixed K=h−1 minimum. At odd h it is ceil(3h²/4), using i=(h−1)/2,j=(h+1)/2. At h divisible by four it is 3h²/4+1, using h/2−1 and h/2+1. At h≡2 mod 4 with h≥10 it is 3h²/4+4, using h/2−2 and h/2+2. Indeed at i+j=h the closest eligible pair determines the minimum, and for i+j≥h+1 the lower bound h(i+j)−(i+j)²/4 is increasing up to 2h and starts at 3h²/4+h/2−1/4. The small cases C₀(2)=3 and C₀(6)=30 follow directly (at h=6 the Farey gap with denominators 3 and 4 is better than any sum-six choice).

For every K, the coefficient including the high delay is ≥h²−h(K+1)/4, by the same increasing lower bound with i+j≥K+1. For odd h and for multiples of four, K=h−1 thus suffices; for h=2 inspect K=1. For h≡2 mod 4 and h≥18 it also suffices. At h=6,10,14 choose K=h−2 and the consecutive denominators (h−2)/2,h/2. This gives
```
C* = h²−h(h−1)/4 + h/(4(h−1))
```
in those three cases. Every smaller K is worse by the preceding general bound. In particular h=3 has C₀=C*=7, which certifies the optimum of the interval tag and common high-offset criterion in the original cubic construction.