# Constructing a derivative fibre with ten original inputs in a quintic tower

Let k=GF(Q), K=GF(Q⁵), E=GF(Q²), L=GF(Q¹⁰) and q=Q⁵. Let the normalized exponent d be one modulo q+1 and −Qʲ modulo q−1, with j=1 or 2. Its inverse supplies the case j=4 or 3, respectively. Write σ for the Qʲ-Frobenius on K. As in the sextic construction the squared power is x²/(n n^σ), where n=N_{L/K}(x). Put n'=N(x+1), w=1/(n n^σ), t=1/(n' n'^σ).

For a non-ground target Y in E of trace p≠0 and norm p² C over k, Tr_k(C)=1. Normalize w=pW, t=pT. Taking norms in x²=(Y+t)/(w+t) and the corresponding equation for (x+1)² gives
```
n²=f(T)/(W+T)²,       (n')²=f(W)/(W+T)²,       f(Z)=Z²+Z+C.
```
Consequently r=T/W satisfies r²=R R^σ, where R=f(T)/f(W). For each non-ground r compute the unique solution
```
R=r r^(σ²) r^(σ⁴)/(r^σ r^(σ³)).
```
Uniqueness follows since a homogeneous solution is fixed by σ² and has square one in k. The ratio equation now becomes an additive quadratic with right side varying in k:
```
(r²+R)W²+(r+R)W=(1+R)C.
```
The implementation solves it for all C in k by a precomputed linear section of the binary Artin–Schreier map and its one-bit solvability test. It skips singular r; completeness of the search is unnecessary for a positive witness.

With Z=(r+1)W+1 and K₀=(r+1)(r^σ+1)(R+1)(R^σ+1)/r², the first norm equation requires
```
p²=K₀ W^σ/(W Z Z^σ).
```
This follows by inserting f(W)=W(r+1)Z/(R+1). The nonzero value is in k exactly when
```
(K₀/K₀^σ)(W^σ)² Z^(σ²)=W W^(σ²) Z.
```
The test uses three ground-field products per candidate after precomputing the linear quantities on a binary basis. For any match take p to be the square root in k, solve the quadratic for Y in E, and recover x² and x. The program requires all ten points obtained from five Q²-Frobenius conjugates and their increment-one partners to be distinct and explicitly evaluates the original exponent d on each. No probabilistic step enters this verification. The sampling selects candidates only.

A small regression uses Q=16, yielding ten original inputs in dimension 40 for each direct orientation. The degree-80 jobs use Q=256. A resource-limit exit without a witness would leave that orientation open.
