# An exact N-dimensional zero-dynamics reduction for Wästlund's recurrence

## Result and scope

Fix integers `1 ≤ k ≤ min(m,n)`, put `R=mn/k`, `h_i=n-k+i`, and use `u=t/R`. Starting from the archived triangular recurrence, this note proves an exact reduction of its zero-governing compression to dimension

\[
N=\frac{k(k-1)}2.
\]

It explicitly identifies all `2k` extraneous zero eigenvalues of the original compression, constructs a quotient matrix `C`, and gives a second description of `C⁻¹` as a rank-one feedback of a block-bidiagonal matrix on a specified invariant subspace. These are algebraic statements about the recurrence for **all** admissible parameters, including `m=k`.

The remaining full conjecture is `ρ(C)≤1`. This note does not prove that bound, identify the recurrence with the registered complex Lebesgue integral in Lean, run a Lean checker, or establish a new complete-target solution. The matrix formulas are accompanied by finite exact consistency checks; those checks do not replace the general proofs below.

## 1. Eliminate every diagonal array entry

Write `(x)_r=x(x−1)…(x−r+1)`, with `(x)_0=1`. For `1≤i≤k`, define the row vector

\[
 d_i(j)=(-1)^{i-j+1}(m-j)_{i-j},\qquad 0\le j<i.
\]

Then the recurrence implies the parameter-independent identity

\[
 \boxed{L_{ii}=\sum_{j=0}^{i-1}d_i(j)L_{ij}.}\tag{1}
\]

This identity also holds at the exceptional terminal corner `i=k=m`.

**Proof.** Put `a_j=(-1)^(i−j)(m−j)_(i−j)` for `0≤j≤i`, so `a_i=1` and `a_j/(m−j)=−a_(j+1)` for `j<i`. Multiply the original recurrence for each `j<i` by `a_j/(m−j)` and sum. This divides only by positive `m−j`; it never divides by `m−i`. The two predecessor terms cancel except for `−L_(i−1,i−1)`. The two terms proportional to `uR/h_i` cancel except for `−(uR/h_i)L_(i,i−1)`. Consequently

\[
 \sum_{j<i}a_jL_{ij}
 =-L_{i-1,i-1}-\frac{uR}{h_i}L_{i,i-1}=-L_{ii}.
\]

The last equality is the ordinary diagonal recurrence when `i<m` and the required separate terminal recurrence when `i=m=k`. This proves (1) in both cases.

At `u=0`, the off-diagonal constants are the previously recorded complete homogeneous polynomials

\[
 c_{ij}=h_{i-j}\left(\frac1m,\frac1{m-1},\ldots,\frac1{m-j}\right)>0,
 \qquad j<i,
\]

while `c_ii=1`. Here the symmetric polynomial `h_r` is distinct from the scalar `h_i=n−k+i` used below.

## 2. A block-bidiagonal inverse operator

Let `x_i=(L_i0,…,L_i,i−1)^T`, and stack these row vectors into a column `x` of dimension

\[
 D=1+2+\cdots+k=\frac{k(k+1)}2.
\]

Define the `i×i` matrices

\[
 D_i=\operatorname{diag}_{0\le j<i}(m-j),
\]

and the lower bidiagonal matrix `U_i` by

\[
 (U_i)_{jj}=i-j,\qquad
 (U_i)_{j,j-1}=(m-j)(i-j+1)\quad (1\le j<i).
\]

Every diagonal entry of `U_i` is positive, so `U_i` is invertible. For `i≥2`, define the `i×(i−1)` predecessor map `V_i` as follows. For `0≤j≤i−2`,

\[
 (V_iv)_j=v_j+(m-j)v_{j-1},
\]

where `v_(−1)=0`. Its last coordinate is

\[
 (V_iv)_{i-1}=d_{i-1}v+(m-i+1)v_{i-2}.
\]

This last formula substitutes (1) for the preceding diagonal entry. The off-diagonal array recurrence is now exactly

\[
 D_ix_i-V_ix_{i-1}=\frac{uR}{h_i}U_ix_i\quad(i\ge2),
\]

with first row `mx_1−1=(uR/h_1)x_1`. Define the block lower bidiagonal matrix `J` by

\[
 J_{ii}=\frac{h_i}{R}U_i^{-1}D_i,
 \qquad
 J_{i,i-1}=-\frac{h_i}{R}U_i^{-1}V_i,
\]

and no other off-diagonal blocks. Let

\[
 q=\frac{h_1}{R}e_{(1,0)}.
\]

Then

\[
 \boxed{(J-uI)x=q.}\tag{2}
\]

Let `ℓ` be the row vector that is zero on rows `i<k` and equals `d_k` on row `k`. By (1),

\[
 F(Ru)=\ell x=\ell(J-uI)^{-1}q.\tag{3}
\]

These are identities of rational functions. Put `c=J⁻¹q`; this is the positive vector of off-diagonal zero-argument constants, and `ℓc=1`.

The diagonal entries of `J` are

\[
 \frac{h_i(m-j)}{R(i-j)}\ge1.
\]

Indeed `(i−j)/(m−j)≤i/m` and `ni≤k(n−k+i)`. Thus `J` is invertible and all poles of the determinant denominator lie outside the open unit disk, as in the original reduction. This pole fact by itself does not control zeros.

## 3. The rank-one compression on these D states

Eliminating the full array's zero-column diagonal states leaves a compression similar to

\[
 \boxed{B=(I-c\ell)J^{-1}.}\tag{4}
\]

To see the rank-one term directly, (2) gives `x=c+uJ⁻¹x`. Since `ℓc=1`,

\[
 F(Ru)=1+u\ell J^{-1}x.
\]

Consequently the terminal row of the unnormalized original operator is `ℓJ⁻¹`, and its compressed off-diagonal block is `J⁻¹−cℓJ⁻¹`, exactly (4). Diagonal scaling by the positive constants `c_ij` only changes basis.

For completeness, this identification holds as an **operator identity**, not merely along the single transform solution. Take any off-diagonal vector `y`, extend it by zero on the diagonal array states, and put `w=(I−K)⁻¹Ty` in the original unnormalized coordinates. The same weighted cancellation proving (1), now applied to `(I−K)w=Ty`, gives `w_ii=d_i w_i` and `w_00=0`: the surviving term is `−(R/h_i)y_(i,i−1)` and cancels against the diagonal equation. The off-diagonal block equations are therefore

\[
 D_iw_i-V_iw_{i-1}=\frac{R}{h_i}U_iy_i,
\]

with zero initial source. Multiplying by `(h_i/R)U_i⁻¹` gives `Jw_D=y`. Hence the original off-diagonal block of `(I−K)⁻¹T` is exactly `J⁻¹`, and its terminal row is `ℓJ⁻¹`, for arbitrary input vectors.

The matrix `I−cℓ` is the projection onto `ker ℓ` along `span(c)`. In particular,

\[
 \operatorname{im}B=\ker\ell,
 \qquad \ker B=\operatorname{span}(Jc)=\operatorname{span}(q).
\tag{5}
\]

These formulas identify the zero eigenspace and its range obstruction without numerical spectral calculations.

## 4. Identify the entire nilpotent part

For `1≤r≤k`, define

\[
 z_r=J^rc=J^{r-1}q.
\]

Because `J` has only a diagonal block and one preceding block in each block row, `z_r` is supported on array rows `i≤r`. More precisely, put

\[
 w_r(j)=\binom rj(m)_j\quad (0\le j<r),
\]

and

\[
 \beta_r=(-1)^{r-1}
 \frac{h_1\cdots h_r}{R^r r!}.
\]

Then its last nonzero row is exactly

\[
 \boxed{(z_r)_{r,j}=\beta_r w_r(j).}\tag{6}
\]

**Proof.** The first row is `z_1=q`, so the formula holds for `r=1`. The binomial identities give

\[
 U_iw_i=iV_iw_{i-1}.\tag{7}
\]

For coordinates before the last, this follows from

\[
 \frac{i-j}{i}\binom ij=\binom{i-1}j,
 \qquad
 \frac{i-j+1}{i}\binom i{j-1}=\binom{i-1}{j-1}.
\]

For the last coordinate, use

\[
 d_rw_r=(m)_r
 \sum_{j=0}^{r-1}(-1)^{r-j+1}\binom rj=(m)_r.\tag{8}
\]

Only the subdiagonal block contributes to row `r+1` of `Jz_r`. Equations (7) and the formula for `J_(r+1,r)` multiply its leading vector by `−h_(r+1)/(R(r+1))`, giving the stated `β_(r+1)`.

For `r<k`, support alone gives `ℓz_r=0`. At the final row, (6) and (8) give the exact nonzero gain

\[
 \boxed{g:=\ell z_k
 =(-1)^{k-1}\frac{(m)_k(n)_k}{k!R^k}\ne0.}\tag{9}
\]

Equations (4) and (5) now imply

\[
 Bz_1=0,\qquad Bz_r=z_{r-1}\quad(2\le r\le k).\tag{10}
\]

The vectors are independent: in their block triangular support pattern, coordinate `(r,0)` has nonzero coefficient `β_r`. Thus

\[
 Z=\operatorname{span}(z_1,\ldots,z_k)
\]

is a `k`-dimensional invariant subspace on which `B` is one nilpotent Jordan block.

There are **no further zero eigenvalues on the quotient**. An elementary proof avoids assuming a Jordan decomposition. Suppose `Bx∈Z`, say `Bx=Σ a_r z_r`. Since `im B=ker ℓ` and `ℓz_k=g≠0`, the coefficient `a_k` is zero. Equation (10) shows that

\[
 B\left(x-\sum_{r=1}^{k-1}a_rz_{r+1}\right)=0.
\]

Its parenthesized vector belongs to `span(z_1)` by (5). Hence `x∈Z`, proving that the induced map on `R^D/Z` is injective and therefore invertible.

## 5. An explicit N-dimensional quotient matrix

Append to `z_1,…,z_k` all standard coordinate vectors `e_(i,j)` with `1≤j<i≤k`. There are `N=D−k` such vectors. The matrix

\[
 P=[z_1\ \cdots\ z_k\ E]
\]

is invertible: in a dependence, take the largest nonzero coefficient of a `z_r` and inspect coordinate `(r,0)`; the standard vectors in `E` have zero there, and earlier `z` vectors have no row `r`.

Define `C` to be the lower-right `N×N` block of `P⁻¹BP`. The lower-left block is zero by invariance of `Z`. The upper-left block is the nilpotent chain (10), so

\[
 \boxed{\det(\lambda I_D-B)
   =\lambda^k\det(\lambda I_N-C).}\tag{11}
\]

Moreover `C` is invertible, by the quotient argument above.

In the original compression, each excluded column indexed by `(i,i)`, `0≤i<k`, is zero: both the corresponding column of `T` and hence that of `A` are zero. Removing these `k` columns and rows multiplies the characteristic polynomial by `λ^k`. Therefore, for the original compression `B_original` of dimension `k(k+3)/2`,

\[
 \boxed{\det(\lambda I-B_{\rm original})
 =\lambda^{2k}\det(\lambda I_N-C).}\tag{12}
\]

This identifies all extraneous zero eigenvalues exactly. It does not assert McMillan minimality after any parameter-specific finite pole-zero cancellations. It gives

\[
 \rho(B_{\rm original})=\rho(C)
\]

when `k≥2`. For `k=1`, `C` is the empty operator and the original compression is nilpotent.

## 6. A second, sparse-feedback description of C inverse

The quotient with all zero modes removed also has a dual description. Define

\[
 V=\bigcap_{r=0}^{k-1}\ker(\ell J^r),
 \qquad
 H=J-q\,\frac{\ell J^k}{g}.
\tag{13}
\]

Only the first row of `J` changes in `H`, because `q` has only its first coordinate nonzero.

The pairing matrix `[(ℓJ^r)z_j]`, with `0≤r≤k−1` and `1≤j≤k`, has zeros when `r+j<k` and has the same nonzero `g` on its opposite diagonal `r+j=k`. It is invertible. Thus `dim V=D−k=N`, and `R^D=V⊕Z`.

For `v∈V` and `r<k−1`,

\[
 \ell J^rHv=\ell J^{r+1}v
 -(\ell J^rq)\frac{\ell J^kv}{g}=0,
\]

because both terms vanish. For `r=k−1`, the two terms cancel because `ℓJ^(k−1)q=g`. Hence `H(V)⊆V`.

Finally, for `v∈V`, using `J⁻¹q=c`, `ℓv=0`, and `ℓc=1`,

\[
 BHv=(I-c\ell)\left(v-c\frac{\ell J^kv}{g}\right)=v.\tag{14}
\]

The quotient map identifies `V` with `R^D/Z`, so (14) proves

\[
 \boxed{H|_V\ \text{is similar to}\ C^{-1}.}\tag{15}
\]

Thus the missing full spectral theorem can equivalently be stated as: every eigenvalue of the explicit first-row feedback operator `H|_V` has modulus at least one. This is a precise structural reduction; it is not yet a proof of that inequality.

## 7. Exact checks and a validated norm obstruction

`minimal_quotient.py` constructs these matrices exactly over the rationals, independently reconstructs the original full `K,T,A,B` recurrence using `exact_compression.py`, and verifies all matrix equalities, characteristic factorizations, chain identities, invariant-subspace identities and feedback right-inverse identities for seven stated triples:

`(k,m,n)=(1,1,4),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(4,4,4),(4,5,6)`.

The script also performs a symbolic two-parameter check that for `k=2` the quotient is precisely `C=[1/2]`, independently of `m,n`. This confirms that known small case; no novelty is claimed for it.

For the concrete nonboundary case `(k,m,n)=(3,4,5)`, the specified quotient is

\[
 C=\begin{pmatrix}
 2/3&0&4/45\\
 5/72&8/9&-5/54\\
 25/48&8/3&-1/36
 \end{pmatrix},
\]

with characteristic polynomial

\[
 \lambda^3-\frac{55}{36}\lambda^2+\frac34\lambda-\frac{10}{81}.
\]

For `(k,m,n)=(4,4,4)`, this same basis has `C_(6,6)=−17/24`, `C_(5,5)=1`, and `C_(5,6)=−149/288`. Consequently:

- No positive diagonal rescaling makes this quotient entrywise nonnegative: it cannot change the negative diagonal entry.
- No positive diagonal weighted infinity norm is at most one: the fifth row retains the diagonal contribution one and a strictly positive absolute off-diagonal contribution.
- The corresponding weighted one norm also exceeds one, using the fifth column's unit diagonal and a nonzero off-diagonal entry.

This rules out that particular weighted-coordinate norm strategy even after removal of all nilpotent modes. It does **not** rule out another similarity, a non-diagonal quadratic norm, a different cone, or a direct spectral argument.

## Source and remaining obligations

Input: the archived W08 recurrence and endpoint convention in `queue/derivation.md` and the independent queue review. Their earlier source checkpoint is `c553f8934821ffbee3e332ab45d1e6b2c5a12ac5`, under `research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/`. The recovered derivation SHA-256 is `7eee953900c828a1251ddb31faf832542eaa38adf6a363219565f41feb2d59cc`; the recovered statement SHA-256 is `57d864ceb55054f81c846e7d957925b4c8e19219d004b0e13e995eeef2cb9c63`.

This note proves structural identities over the archived rational recurrence. To finish the catalog target, one still needs the uniform `ρ(C)≤1` theorem and the exact Lean bridge to its registered integral. No complete-target proof, official checker verdict, canonical submission, acceptance, or prize award is asserted.
