# Exact quadratic-subfield output fibres in arbitrary odd relative degree

Let k=GF(Q) for a binary power Q, let h≥3 be odd, K=GF(Qʰ), L=GF(Q²ʰ), E=GF(Q²), and let σ:x↦x^(Qʲ) generate Gal(K/k). Normalize d to residues 1 on the L/K unit circle and −Qʲ on K*. The formula below gives every derivative count at targets y∈E outside k. It applies to composite h without discarding intermediate subfields.

Write Y=y², p=Tr_{E/k}(Y) (nonzero), C=N_{E/k}(Y)/p², so Tr_{k/F₂}(C)=1. For each r∈K outside k put
```
R = (∏ even i, 0≤i<h, r^(σⁱ)) / (∏ odd i, 0≤i<h, r^(σⁱ)).
```
Solve the additive quadratic
```
(r²+R)W²+(r+R)W=(1+R)C .
```
For its solutions put Z=(r+1)W+1 and K₀=(r+1)(r^σ+1)(R+1)(R^σ+1)/r². Count the ordered pairs (r,W) satisfying
```
p² = K₀ W^σ/(W Z Z^σ).
```
Denote their number by N(p,C). At the specified target the exact original fibre size is
```
δ(y) = N(p,C) + 2 [ Tr_{k/F₂}(1/(p C))=0 ].
```
The conjugate target y^Q has the same count. Count each matching pair once per target. In particular, x+1 is already represented by the distinct ordered partner (1/r,rW).

## Derivation and the reverse implication

For x outside E let n=N_{L/K}(x), n'=N_{L/K}(x+1) and w=1/(n n^σ), t=1/(n' n'^σ). The squared monomial map is x²w and its derivative Y equals x²(w+t)+t. Because Y is outside K, w+t≠0. Put W=w/p,T=t/p, r=T/W and f(v)=v²+v+C. Taking the norms in x²=(Y+t)/(w+t) and its increment-one counterpart gives
```
n²=f(T)/(W+T)²,      (n')²=f(W)/(W+T)².
```
The two squared multiplier identities imply that R=f(T)/f(W) satisfies R R^σ=r². The alternating product in the statement solves this equation since h is odd; uniqueness follows from the fact that any homogeneous solution lies in Fix(σ²)=k and has square one. Cross multiplication of f(rW)=Rf(W) gives the additive quadratic. Substitution of f(W)=W(r+1)Z/(R+1) gives the displayed formula for p².

If nonzero r lies in k and is different from one, then R=r and the quadratic reduces to W²=C/r. Thus W,T,w,t are in k, forcing x in E by the equation for x². For r outside k the three coefficients R+1, r²+R and r+R are nonzero: vanishing and R R^σ=r² would force r=1 or r=r^σ. Also f has no K-root since its absolute trace obstruction persists in odd degree h. Thus W and Z are nonzero. Conversely, for any counted pair set T=rW, w=pW, t=pT, and take the unique x in L with x²=(Y+t)/(w+t). The two displayed norm identities hold by construction. The equation fixing p² proves the first squared multiplier identity. The equation R R^σ=r² then supplies the second. Squaring is injective, so the original w and t equal the actual multipliers of x and x+1; x is outside E since r is outside k. This constructs the unique input for the prescribed target and each counted (r,W).

On E the exponent is −Q. For a nonground y the two exceptional endpoints are absent and the derivative equation there is x²+x=y^(−Q). The trace down to GF(2) is Tr_k(1/(pC)), using trace invariance under squaring and p/N(Y)=1/(pC). Thus there are exactly zero or two E inputs as stated.

## Computing the complete subfield output distribution

Enumerate all r outside k, solve at most two additive roots per C with Tr(C)=1, compute the candidate p², and retain it exactly when it belongs to k*. This produces the entire distribution on Q²−Q target values. A binary Artin–Schreier section can be precomputed, or used linearly on a basis of k. The field-operation count for fixed h is O(Q^(h+1)) with a logarithmic cost if inverses and Frobenius maps are implemented by ordinary powering. A direct scan in L takes Q^(2h) original inputs.

The accompanying checker computes complete distributions in twelve parameter settings. In seven of them it also independently evaluates the original squared power at every point in L and checks every target pair against the formula. For h=5 and Q=16, shift 1 gives 120 non-ground targets of multiplicity zero, 96 of multiplicity two, 16 of multiplicity twelve, and 8 of multiplicity twenty. Shift 2 gives 120,96,8,16 targets of multiplicities 0,2,10,12 respectively. These are full counts on the quadratic subfield outside k. The maximum over all target values of L may be larger.

    node check-relative.js
