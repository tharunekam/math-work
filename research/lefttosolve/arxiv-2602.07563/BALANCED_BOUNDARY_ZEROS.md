# Genuine real zeros on every nonsaturated balanced board

Let \(q=k+a>k\), where \(k\ge3\) and \(a\) are integers. Write \(F(u)=\mathbb E\exp((q^2/k)u C_{k,q,q})\) for the physical matching transform in its initial disk and for its rational continuation elsewhere. Set
\[
 U_1=1+\frac{a}{q(k-1)},\qquad U_2=1+\frac{2a}{q(k-2)},\qquad
 U_*=\frac{k(q-1)^2}{(k-2)q^2}.
\]
The first positive real zero of the **reduced rational transform** belongs to \((U_1,U_2)\) whenever \(a\ge2\), and also when \(a=1,\ 3\le k\le14\). If \(a=1,\ k\ge15\), there is a genuine real zero in \((U_2,U_*)\), and the first positive real zero lies in \((U_1,U_*)\). This latter assertion allows additional zeros between the two boundary pivots. All of these zeros are outside the conjectured unit disk.

The proof also gives an exact residue formula for arbitrary feasible rectangular integer dimensions. Its sign can reverse under a change in aspect ratio. In particular at every rank \(k=4j+3,\ j\ge1\), the residual at the first interior pivot has **positive** residue in the coordinate \(t=k^2(1-u)\) when \(n=k+1\) and \(m\) is sufficiently large. At \((k,m,n)=(7,120,8)\) the pole is \(t=-50519/4800\) and its residue is
\[
 \frac{557445387812443438119602769139}{951873639642865808179200000000000000}.
\]

## Finite residue from the physical recurrence

Use \(K=k-1,\ L=k-2,\ m=k+a,\ n=k+b,\ z=mn u/k\) and
\[
 L_{s,d}=m-d-z(s-d)/(b+s),\qquad z_*=(m-1)(n-1)/L,\qquad w=1-z_*/n .
\]
Let \(c_{s,d}=mn(s-d)/(k(m-d)(b+s))\) for \(1\le s\le k,\ 0\le d<s\).
The boundary product \(J\) is the product of \((1-c_{s,d}u)^{-1}\) for \(d=0\) or \(s=k\), including their intersection only once. Set \(p=k!/k^k\) and \(S(t)=F(u)/(pJ(u))\). At \(z=z_*\) there is exactly one vanishing *interior* pivot, at \((K,1)\). Indeed the interior pole in coordinates \(i=k-s,d\) is \((m-d)(n-i)/(k-i-d)\), strictly increasing in either index for positive remaining population. States with zero population have no pole.

In the [exact corner recurrence](FIXED_INTEGER_SURPLUS_EDGE_PROFILE.md) the boundary is \(Y_{s,0}=1\), \(Y_{s,d}=0\) for \(d>s\), and
\[
 L_{s,d}Y_{s,d}=L_{s,0}Y_{s-1,d}
   +\frac{s-d+1}{k-d+1}L_{k,d-1}Y_{s,d-1},\qquad
 S(t)=(k/m)^k\sum_{d=0}^{K}Y_{K,d} D_{k-d}.
\]
Here \(D_l=\sum_{j=0}^{l}\binom{\nu}{j}(-w)^j,\ \nu=-a/w\), evaluated at \(z_*\); at other marks use the corresponding \(w=1-z/n\). At \(z_*\), \(w<0\) since \(z_*-n=((b+K)(a+1)-L)/L>0\).

Put \(C=(a+K)(b+1)/L,\ B=(b+K)(a+1)/L,\ h=(m-1)/(n(a+1))\). Define
\[
 W=\sum_{j=0}^{K-1}(K-j)(b+K-j)
       \prod_{v=0}^{j-1}\frac{(C-1)v-B}{C(v+1)},\qquad
 E=h^K\left[\binom{\nu}{K}(B-1)^K+
       \frac nK\sum_{j=0}^{K-1}\binom{\nu}{j}(B-1)^j\right].
\]
Then, at the corresponding finite value of \(t\),
\[
 \operatorname{Res} S=(k/m)^k \frac{k^2(a+kw)}{mnL}\,W E. \tag{1}
\]
This identity also represents zero if the candidate singularity is removable. At \(d=1\),
\((b+s)L_{s,1}=C(K-s)\) and \((b+s)L_{s,0}=(C-1)(K-s)-B\). Dividing \(Y_{s,1}\) by the nonzero \((a+kw)/k\) gives a scalar recurrence forced by \(s(b+s)\). Iterating from \(s=K\) backwards through \(s=1\) produces precisely \(W\) in its singular numerator. In the coordinate \(t\), the derivative of the singular denominator \((b+K)L_{K,1}\) is \(mnL/k^3\). This proves all factors through \(W\).

For \(d=e+1\ge2\), one has \(L_{K,e+1}=e(a+1)/L\). Multiplying the successive vertical transmission factors gives the residue of \(Y_{K,e+1}\) relative to that of \(Y_{K,1}\) as
\[
 \frac{K-e}{K}\binom{K-\nu}{e}c^e,\qquad c=wL/(a+1).
\]
This algebraic computation works by linearity also when the initial residue vanishes. Multiplication by \(D_{K-e}\) and summation gives the coefficient
\[
 [z^K]\frac{(1-wz)^\nu(1+cz)^{K-\nu-1}(1+\nu c z/K)}{1-z}.
\]
Under the formal change \(z=t'/(1-ct')\) in its residue formula, it becomes
\[
 [t'^K]\frac{(1-(w+c)t')^\nu(1-(1-\nu/K)c t')}{1-(1+c)t'} .
\]
Use \(1+c=h,\ (w+c)/h=1-B,\ 1+\nu c/K=nh/K\). Expanding the last geometric denominator gives \(E\), establishing (1).

If \(a\ge b\), the terminal factor \(E>0\). Indeed
\[
 \nu-(K-1)=\frac{a-b-1}{B-1}.
\]
For \(a\ge b+1\) every binomial coefficient through index \(K\) is nonnegative. If \(a=b\ge1\), then \(B-1>1\), so \(K-2<\nu<K-1\). The sole negative term at \(K\), combined with the \((K-1)\)st term, leaves \((n-1)\binom{\nu}{K-1}(B-1)^{K-1}/K>0\). At \(a=b=0\), \(\nu=0\) and the result is immediate. The prefactor \(a+kw=m-kz_*/n<0\).

Orient \(m\) as the long side. At fixed \(k,b\) and \(a\to\infty\), the product in \(W\) tends to \((-1)^j\binom{\sigma}{j}\) with \(\sigma=(K+b)/(b+1)\). Taking the coefficient of \(x^{K-1}\) in \((1-x)^{\sigma-3}((1+b)+(1-b)x)\) gives
\[
  W_\infty=\frac{K+b}{K-1}\binom{K-\sigma}{K-2}.
\]
For \(b=1,\ K=4j+2\) this coefficient is strictly negative. This proves the asserted infinite family of positive finite residues.

## Balanced nonsaturated boards

Set \(a=b\ge1\). Now \(B=C>2\), \(\rho=1-1/C\), and \(\tau=B/(C-1)<2\). The incoming factor is
\[
 W=[x^{K-1}]
 \left(\frac{1-\rho x}{1-x}\right)^\tau
 \left(\frac{1+x}{(1-x)^{3-\tau}}+\frac{a}{(1-x)^{2-\tau}}\right)>0.
\]
The first factor is the exponential of a series with nonnegative coefficients, by expanding its logarithm. The first summand of the second factor has positive coefficients in every degree. Formula (1) therefore gives a strictly negative residue, so \(S\) tends to minus infinity as \(u\uparrow U_*\) from below. The algebraic normalization has canceled all boundary poles in \(S\).

On the open interval \((1,U_*)\), the only possible poles of the physical \(F\) are the two boundary values \(U_1,U_2\). In general the nonunit boundary values have form \(1+ae/[q(k-e)]\), \(1\le e<k\). This increases in \(e\); the first two are strictly below \(U_*\) by substitution. The third would lie below or at \(U_*\) only if \(a q\le k-3\), impossible for integer \(a\ge1\). Both listed values occur twice in \(J\).

At \(U_e\), \(i=k-e,\ z=q(a+i)/i,\ w=-a/i\). The coefficient \(L_{i,0}\) vanishes on row \(i\) and \(L_{k,e}=0\) cancels vertical transfer to column \(e+1\). The recurrence consequently vanishes for \(d>e\) in rows \(s\ge i\). Also \(D_{k-d}=(1+a/i)^i\) for \(d\le e\), a full finite binomial sum. After dividing \(S(U_e)\) by the positive \((k/q)^k(1+a/i)^i\), the remaining value is \(\sum_{d=0}^e Y_{K,d}\).

For \(e=1\) this is \(1-aK/[k(a+1)]>0\). For \(e=2\), row \(i=L\) gives
\[
 x_1=-2aL/[k(a+2)],\qquad x_2=a^2L(L-1)/[kK(a+2)^2].
\]
The second value is zero when it is exterior at \(L=1\). Put \(A=-aq/[L(q-1)]\). At the final prefix row \(K\), the two remaining entries are
\[
 y_1=(q-1)(Ax_1-2aK/(kL)),\qquad
 y_2=\frac{L(q-1)}{aq+2L}(Ax_2-a y_1/K).
\]
After collecting \(1+y_1+y_2\), at \(a=1\) it is
\[
 \frac{2(k+1)(k^3-16k^2+25k-12)}{27k(k-2)(k-1)^2}.
\]
The integer cubic is negative on \(3\le k\le14\) by direct substitution, positive at 15 and increasing thereafter. For \(a\ge2\) the sum is \(-2(a+k)g/[k(a+2)^3(k-2)(k-1)(a+k-2)]<0\). To verify the sign in a positive basis, put \(A'=a-2,\ r=k-3\). Expansion yields
\[
\begin{aligned}
g={}&A'^5+(3r+18)A'^4+(3r^2+42r+127)A'^3\\
 &+(r^3+30r^2+213r+436)A'^2+
 (6r^3+92r^2+454r+720)A'+4r^3+72r^2+324r+448 .
\end{aligned}
\]
Thus neither boundary value can be a numerator zero. When \(S(U_2)<0\), continuity gives a zero in \((U_1,U_2)\). In the other sign case, the negative residue gives a zero in \((U_2,U_*)\). On either open interval \(J\) is finite and nonzero, so these are actual reduced-transform zeros.

Finally, the minimum of all \(q^2\) edge times is independent of its location and of the remaining excess times. Subtracting it from every entry shows \(Y=(q^2/k)C\) is a sum of an independent unit exponential and a nonnegative variable \(X\). Hence the actual transform of \(X\) equals \((1-u)F(u)\) near zero. Its nonnegative moment series has positive radius and the rational continuation has no real positive pole below \(U_1\), since the unique natural unit pivot is canceled. Pringsheim's theorem shows the moment series converges for \(0\le u<U_1\), where it is strictly positive. At \(U_1\), the calculation gives \(S(U_1)>0\). The rational factor \(J\) has a double pole there, so this boundary cannot be a reduced zero. This excludes earlier reduced zeros and proves the stated bounds on the first positive real zero.

The [exact arithmetic checker](check_balanced_boundary_zeros.py) uses an independent polynomial path evaluation at the poles, before any normalized recurrence division. It checks 187 complete residue formulas with transposition and 204 boundary values, including both sides of the sign change.
