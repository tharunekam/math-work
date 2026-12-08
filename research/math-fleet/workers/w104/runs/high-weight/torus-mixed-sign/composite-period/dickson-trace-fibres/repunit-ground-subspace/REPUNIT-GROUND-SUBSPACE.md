# Exact repunit ground derivative criterion via three-dimensional subspace polynomials

W104/W23 A401119 research. Ordinary mathematics; no claim of new literature priority or of the registered universal theorem.

For K=GF(2^m), k>=2 and d=2^k-1, put D_d(x)=x^d+(x+1)^d. For x not 0 or 1, multiplying D_d(x)=y by x(x+1) gives
```
L_y(x)=x^(2^k)+y*x^2+(y+1)*x=0.
```
Both 0 and 1 belong to the F2-linear kernel for every y, and both have derivative 1. Thus the exact output count is 2^dim ker L_y - 2 for y != 1, including zero; at y=1 it is 2^gcd(k-1,m), since x^(2^k)=x^2 iff x^(2^(k-1))=x. Differential uniformity exceeds four iff some L_y has kernel dimension at least three.

For any three-dimensional F2-subspace V containing 1 the monic subspace polynomial is
```
P_V(X)=X^8+c4*X^4+c2*X^2+c1*X, c1=1+c4+c2 != 0.
```
It is linearized by the identity P_{U+F2*v}=P_U^2+P_U(v)P_U, starting from P_{0}=X. Its linear coefficient is nonzero because its eight roots are distinct. The remainder of X^(2^i) modulo P_V is A_i X+B_i X^2+C_i X^4, with initial triple (1,0,0). Squaring and replacing X^8 gives
```
A_(i+1)=C_i^2*c1
B_(i+1)=A_i^2+C_i^2*c2
C_(i+1)=B_i^2+C_i^2*c4.
```
Evaluation at 1 gives A_i+B_i+C_i=1. Hence V is contained in ker L_y iff C_k=0 and y=B_k: the remainder of L_y has degree at most four and vanishes at eight points iff it is zero. Conversely, every kernel of dimension >=3 contains such a V. This is an exact all-degree criterion with no search over ambient torus slopes.

## One-parameter criterion for d=15

At k=4, C_4=c2^2+c4^3. Since K is perfect, C_4=0 iff c4=t^2 and c2=t^3 for a unique t. Thus the relevant V correspond bijectively to t with c=1+t^2+t^3 != 0 for which P_t(X)=X^8+t^2 X^4+t^3 X^2+c X splits completely over K. Put w=X^2+X. Direct substitution gives P_t(X)=w^4+(1+t^2)w^2+c w. Therefore it splits completely iff the cubic w^3+(1+t^2)w+c has three distinct roots in the absolute-trace-zero subspace, equivalently its monic gcd with Tr_m(W)=sum_{j=0}^{m-1} W^(2^j) has degree three. The corresponding output is B_4=c^2+t^7. This gives a single-field-element parameter census with bounded-degree polynomial arithmetic, O(m) squarings per parameter.

Let N6,N14 count outputs with exactly six and fourteen inputs; let T count qualifying parameters. At y!=1, kernel dimension three yields one three-dimensional V containing 1; dimension four yields seven, the 2-dimensional subspaces of the 3-dimensional quotient by span(1). At y=1 the kernel dimension is gcd(3,m), contributing one V iff 3 divides m. Hence
```
T=N6+7*N14+[3 divides m].
```
All positive fibre sizes are 2,6,8,14 (8 only at y=1). Complete original-power histograms and entire parameter enumeration, including pointwise output multiplicities, agree for degrees 1..12, also in nonpermutation dimensions. This is not an all-degree closed point-count or unrestricted H4.

## Wider fixed-ground witnesses

A companion bounded trace-polynomial gcd search tests 25 odd ground exponents 11,13,15,19,21,23,25,27,29,31,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63 with r<2^m-1 and gcd(r,2^m-1)=1. Completed all eligible tests for m=4..51 and m=54, partial in m=52,53,55..58. For m=4..10 complete physical histograms were used; larger misses remain unresolved. Independently checked 727 six-input witnesses in 55 irreducible models, 13,086 derivative evaluations (direct, positive period shift, binary rotation), 33,152 small histogram inputs, 5,156 difference inverses. For ambient M divisible by m, restriction to GF(2^m) transfers the certificate for r and its binary rotations modulo 2^m-1; inverse permutations have equal maximum differential uniformity, hence inverse rotations also transfer where defined. Counting distinct eligible target pairs among the same 25 exponents in 4<=M<=77 gives 259 additional exclusions beyond 727 direct witnesses, with 357 pairs not certified by this corpus. No new priority or unrestricted counts claimed. All 727 generated canonical Lean candidates are uncompiled. The corpus and reproducer are preserved in local archive repunit-ground-subspace-20261208.zip (SHA256 d5664d79961e961fa99d20deb4da23a1ffc9e54e06888326cd0415293f13eaea); the finite corpus SHA256 is e0c588cf73348a4b27b469feca0045a64354700301549391fc61a7a90738e2a5.
