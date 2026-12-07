# Mixed covers with one vertex weight per part

For a finite weighted bipartite tournament, write \(C_A,C_B\) for the two minimum pure-cover costs and \(M=M_{AAB}+M_{ABB}\) for the actual square-hitting cost. Suppose all \(n\) row vertices have common weight \(\alpha>0\) and all \(m\) column vertices have common weight \(\beta>0\). Interchanging the part labels is allowed. With \(n,m\ge2\),
\[
 C_B\le M_{ABB}+(m-1)(\beta/\alpha)M_{AAB},\qquad
 C_A\le M_{AAB}+(n-1)(\alpha/\beta)M_{ABB}.
\]
To replace an AAB face, for each completing fourth vertex choose an ABB face of its square. There are at most \(m-1\) choices. Each replacement weighs \(\alpha\beta^2\), whereas the original face weighs \(\alpha^2\beta\). Retaining the old ABB faces and all replacements supplies an ABB-only cover. This proves the first inequality; the second is identical with labels exchanged.

Let \(r=(m-1)\beta/\alpha,\ s=(n-1)\alpha/\beta\). If either is at most one, one pure cover has cost at most \(M\). Otherwise the worst type mix is at the intersection of the two affine bounds, giving
\[
 \min(C_A,C_B)/M\le\frac{rs-1}{r+s-2}
 \le\frac{1+\sqrt{(m-1)(n-1)}}2 .
\]
When \(\alpha=\beta\) exactly, the sharper first bound becomes \(1+(m-2)(n-2)/(m+n-4)\); at \(m=n=2\) the bound is one. For \(M=0\), the conversion inequalities directly give zero.

Together with SHARP_ONE_TYPE_BLOCK.md, these bounds establish the coefficient-eight inequality for every mixed cover whenever \(K_*\,\min(C_A,C_B)/M\le8\). This includes all globally uniform weights with one part of size at most four and the other unrestricted, and all per-part uniform weights with \((m-1)(n-1)\le35\). For the latter, \(K_*<23/10\) and \(\sqrt{35}<137/23\), yielding \(K_*(1+\sqrt{35})/2<8\).

## A finite-mass improvement for the boundary product 36

Normalize the threshold to one. For an ABB-only cover the coefficient \(K=16/7\) suffices whenever its opposite full mass \(A\le39/2\), without any bound on the number of vertices or on \(B\). Set \(e=K/2-K^2/12=104/147\). Strengthen the row prefix bound (2) in SHARP_ONE_TYPE_BLOCK.md by adding \(e s_a^2\) on its right. When \(B\ge1\), this follows from
\[
 3(s-c)_+^2+Ksc\ge(K-K^2/12)s^2 .
\]
For \(c\le s\) complete the square to \(3[c-(1-K/6)s]^2\); for \(c\ge s\) use \(Ksc\ge Ks^2\). When \(B<1\), the earlier row expansion already has surplus \((3-K/2)s_a^2\ge e s_a^2\).

Put \(S=\min(1,B)\) and \(X=\int_0^S V(u)du=\sum_a p_as_a\). Weighted Cauchy gives the extra objective lower bound \(eX^2/A\) if \(A>0\). The coefficient's full scalar integral is \(440/441\), leaving a gap of \(1/441\). If \(A,B\le1\), the small-mass Jensen argument settles the original target; if \(A=0\), the same direct one-part inequality is immediate. Otherwise, consider \(L\ge1\), \(3D_1<1\). For \(B<3/4\) we have \(A\ge1\) in the outstanding case, and the extra term \((3A-K/2)(1-B)^2\ge(3-8/7)/16>1/441\) pays the gap.

For \(S\ge3/4\), the prefix residual integral gives \(S-X\le\int_0^S(1-V)_+\le\sqrt{S D_1}<\sqrt{S/3}\). Since \((S-1/4)^2-S/3=(S-3/4)(S-1/12)\ge0\), this gives \(X>1/4\). Consequently
\[
 eX^2/A> (104/147)/(16A)\ge1/441
\]
for \(A\le39/2\). The nonnegative tail compensation when \(B<1\le A\) is retained, as in the original prefix proof. This proves the finite-mass improvement. For \(L\le1\) the direct original small-mass estimate is independent of \(K\).

If \(3\le m,n\) and \((m-1)(n-1)\le36\), then both counts are at most 19. In a hypothetical violating weighting clip every coordinate above one, as in ONE_TYPE_BLOCK.md: the original objective cannot increase and the normalized target stays one. Clipping preserves equality of weights within each part. The clipped masses are at most 19, so both pure covers work at \(16/7\); their conversion factor is at most \(7/2\), with product eight. Thus **every 7-by-7 per-part-uniform orientation and mixed cover satisfies the coefficient-eight inequality**, as do all other count pairs in this range. Parts of size at most one have no alternating square and do not require a conversion estimate.
