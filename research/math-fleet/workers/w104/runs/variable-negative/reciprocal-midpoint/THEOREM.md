# Excluding the reciprocal-norm midpoint in every registered half-degree

Let m be odd, m≥7, q=2^m, k=(m+1)/2, j=k+1, s=2^j. The power F(x)=x^(s−q−1) on L=GF(q²), with F(0)=0, has a derivative with at least six distinct inputs. In fact the derivative at increment one suffices. The theorem includes all odd m, with no eventual exceptions. The proof uses a square root of Frobenius on a surface and direct finite witnesses.

## Parameter equations and the square root of Frobenius

Work first at a fixed odd m. Set K=GF(q), choose ω²+ω+1=0 and write x=t(z+ω), with t,z∈K, t outside {0,1}, c=t+1, n=N(x), u=n+c=N(x+1), b=n/c. Since F(x)=x^s/N(x) away from zero, D(x)=(c x^s+n)/(nu). A target r+ω with r∈K imposes nu=ct^s and z^s=r+(j mod 2)+1/u. Raising the norm equation n=t²(z²+z+1) to the s-th power gives n^s=t^(2s)(r²+r+1+u^(−2)+u^(−1)). These steps reverse for c≠0,1 using the unique s-th root in K.

Use capital letters for the 2^k-th powers of c,b,r. Applying this automorphism twice squares each argument. Put v=(C+1)^2, w=(c+1)^4, A=r²+r+1, D=R²+R+1. Then t^s=v, n^s=C²B² and 1/u=b/v. Substitution in the norm equation gives the following four equations, the last and the second being transforms of the preceding coordinate conditions.
```
b²+b=v/c,                  B²+B=w/C,
v² A=C²(B²+b)+v/c,        w² D=c⁴(b⁴+B)+w/C.                    (1)
```
Conversely, at the stated Frobenius values choose z by z^s=r+(j mod 2)+b/v. Then v²(z²+z+1)^s=v²A+b²+bv=C²B²=n^s by (1) and b²+b=v/c. Inverting the s-th power gives the required original norm, and x,x+1 have derivative r+ω. The coordinate c distinguishes pairs with different relative traces.

Treat (1) as equations over F2 with c,C outside {0,1} and no Frobenius constraints. This surface is étale over the two-dimensional (c,C)-open: each step adjoining b,B,r,R has Artin–Schreier derivative one. It is also étale over (r,R). Differentiation gives db=v dc/c² and dB=w dC/C², followed by dr=dc/c² and dR=dC/C². The latter Jacobian is invertible throughout the open.

Let U be the triple fibre product over (r,R), restricted to pairwise distinct c_i and pairwise distinct C_i. It is smooth of pure dimension two, including at all the certificate points. The endomorphism Θ sends each coordinate pair (u,U') to (U',u²) and satisfies Θ²=Fr₂. It preserves (1) and all exclusions, in both directions on geometric points. For odd m, Fix(Θ^m) has each coordinate in GF(2^m) with its capital partner equal to its 2^k-th power. Every fixed point of this surface gives three disjoint original input pairs.

## A component stabilized by Θ

Over the rational function field in r,R, write
```
H=(v²A+v/c+Cw)/C²,          H'=H(C,c²,D).
```
Here the notation H(c,C,A) means the displayed expression with v=(C+1)², w=(c+1)^4. Equations (1) give B+b=H, b²+B=H'. Thus the two tag equations are H²+H=v/c+w/C and H+H'=v/c. Conversely these two equations, b²+b=v/c and B=b+H recover (1). Clearing the allowed denominators gives P(c,C)=Q(c,C)=0, with x=c and z=C:
```
P=A² x²(z⁸+1)+A x²(z⁶+z²)+x¹⁰z²+x²z²+x(z⁶+z²)+z⁴+1,
Q=A x⁴(z⁴+1)+D(x⁸+1)z²+x⁸z+x³(z⁴+1)+x²(z⁶+z²)+z.
```
The binary Sylvester determinant in z is x⁸(x+1)^32 times a nonzero polynomial of x-degree 36 over F2[A,D]. The supplied determinant program takes the two 10-term polynomials as input, performs exact polynomial arithmetic in characteristic two and writes the complete reduced coefficient table. Both (r,R) vary independently, so the resultant stays nonzero over F2(r,R). Every generic c is a root of the degree-36 polynomial. For each c, the leading coefficient of Q as a degree-six polynomial in C is c²≠0. For each (c,C), b lies in a quadratic extension, and B follows from H. Thus the primes in the normal separable splitting group of the tag cover are at most 36. Purely inseparable factors, if present in the elimination polynomials, do not change this bound. Ordered triples introduce no larger prime in the common normal closure.

At m=41 the certificate has three distinct traces, witnessed by the row beginning `41 9 13a90eb7665`. This is a smooth fixed point of Θ^41. Its geometric component Z is unique, so Θ^41 and Fr₂^41 both preserve Z. Each component of the smooth nonempty U dominates the parameter plane because its map is étale. The constant-field quotient of the normal closure therefore controls the Frobenius orbit of Z. The orbit length divides 41 and a group order with prime factors at most 36. Consequently Fr₂ fixes Z, and since Θ²=Fr₂ and Θ^41 fixes Z, Θ itself fixes Z.

## Counting fixed points with an explicit threshold

Take the reduced closure of U in the product of the fourteen coordinate projective lines for r,R and the three copies of c,C,b,B. The product map Θ extends to this compactification, since the factor maps swap projective lines and square homogeneous coordinates. The closure and its reduced boundary are invariant, and Θ² is ordinary binary Frobenius. Apply Varshavsky's compactified trace formula (Theorem 2.3.2(c)) to the correspondence (Θ,id), with the constant sheaf on U extended by zero. Both ramification bounds for the second projection are at most one. Thus for m=2h+1, h≥1, the number of geometric fixed points in U of Θ∘Fr₂^h equals the alternating trace of Θ^m on its compactly supported ℓ-adic cohomology (ℓ odd).

The top cohomology of the smooth surface is a sum of one top class per geometric component. The finite radicial pullback on these generators has positive degrees. A component fixed by Θ has degree two under Θ, since the square of that degree is the degree four of Fr₂ on a surface. The component Z therefore contributes 2^m to the top trace. Every other fixed component contributes nonnegatively. All lower eigenvalues of Θ have absolute value at most 2^(3/4), since their squares are eigenvalues of Fr₂ and Deligne's weight bound on H_c^i is 2^(i/2).

For an explicit Betti bound, embed U in affine 12-space using coordinates r,R, three triples (c_i,C_i,b_i) and an inverse coordinate. The nine equations are P,Q and c_i(b_i²+b_i)=v_i for each tag. The final equation inverts
```
∏_i c_i C_i(c_i+1)(C_i+1) · ∏_{i<j}(c_i+c_j)(C_i+C_j).
```
The first nine have total degree at most 14 after A,D are substituted. The tenth has degree 19. The surface has dimension two in this presentation and is a set-theoretic complete intersection. Wan–Zhang's affine complete-intersection bound gives total compact Betti number ≤binomial(11,9)·20^12. Consequently
```
#Fix_U(Θ^m) ≥ 2^m − 55·20^12·2^(3m/4).
```
The right-hand side is positive for m≥231, as verified by the integer comparison 2^231>(55·20^12)^4.

## Finite range

The independent verifier evaluates the signed power using its positive representative modulo q²−1, at six explicit original inputs per certificate. It also independently checks field irreducibility, all four equations (1), the field coordinates, and the determinant coefficient table. The files cover every odd m=7,…,91, including a separate unrestricted derivative at 9, and every prime 93≤m≤229.

If h divides odd m, then on GF(2^(2h)) the q-power gives the 2^h conjugation. The index j(m)−j(h)=(m−h)/2 is an integer multiple of h. The restricted numerator is therefore either the original numerator or its quadratic conjugate. Norms are fixed under conjugation, so both possibilities preserve every collision, including the six certified inputs. Every odd m from 7 to 229 has one of the certified divisors, as verified in verified.json. This completes the finite range.

## Reproduction and references

Run `python3 verify.py` with the sibling seven-minus-q packet available. Python's standard library suffices. To reproduce discovery, use `python3 resultant.py`, compile search.cpp using `g++ -O3 -std=c++17 -mpclmul`, then use inputs.txt on standard input. For the larger primes, run `python3 build_wide.py`, compile wide.cpp with the same flags and supply wide-inputs.txt. The two search variants are discovery tools. All mathematical certificates are replayed by separate integer arithmetic.

- Yakov Varshavsky, *Lefschetz–Verdier trace formula and a generalization of a theorem of Fujiwara*, GAFA 17 (2007), Theorem 2.3.2(c), https://arxiv.org/abs/math/0505564.
- Daqing Wan and Dingxin Zhang, *Betti number bounds for varieties and exponential sums*, Advances in Mathematics 490 (2026), 110852, DOI 10.1016/j.aim.2026.110852. See the affine complete-intersection estimate, Theorem 1.2.1 in the author's 2026 PDF, https://zhangdingxin.gitlab.io/math/pdf/betti.pdf (Theorem 1.2.2 in arXiv v1, https://arxiv.org/html/2501.12623v1).
- Pierre Deligne, *La conjecture de Weil II*, Publications Mathématiques de l'IHÉS 52 (1980), compactly supported weight bound, https://doi.org/10.1007/BF02684780.

This is a mathematical proof with finite machine-replayed components. The registered universal orbit count requires further work and its own Lean proof.
