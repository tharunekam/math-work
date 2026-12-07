# Inverting the reciprocal reduction and its least integral parameters

Fix ordered positive integer coefficients \(a<b<c\) and a finite list of distinct positive marks \(x_i\) with \(y_i^2=(1+ax_i)(1+bx_i)(1+cx_i)\), choosing \(y_i>0\). Add \(x_0=0,y_0=1\). In particular six positive marks give seven rows of the second hypothesis of the [stock-accepted reciprocal reduction](R2Accepted.md).

Write \(d=b-a,\ e=c-b,\ J=de(c-a)\). Denote \(1+ax,1+bx,1+cx\) by \(A,B,C\). Form the five positive integers
\[
u(x)=(cdeA,\ acdBC,\ adeC,\ aceAB,\ abdC^2).
\]
For any common positive multiple \(T\) of the ordinates, let \((k,l,n,w,s)=(T/y)u(x)\). Direct multiplication, \(ABC=y^2\), and the two coefficient differences give
\[
kl=T^2ac^2d^2e=K,\qquad nw=T^2a^2cde^2=V,\qquad n+s=l,\qquad kws=nl(k+w).
\]
For \(S=T^2a^2bc^2de\), the three coordinates \(l(k+w),lw,ws\) are \(SA/a,SB/b,SC/c\). The base row has coordinates \(S/a,S/b,S/c\), and each marked row adds \(Sx\) to all three. Consequently the remaining existence hypothesis H2 is equivalent to the original six-input existence problem, using the checked forward implication and these integer formulas. The converse is an ordinary mathematical statement here. Its companion Lean source is a candidate for independent compilation.

The earlier [ReciprocalHuff.md](../ReciprocalHuff.md) gives the necessary reciprocal parametrization and both fixed products in its section “Correspondence”. Substituting \(L=Tcde\) there gives exactly the four coordinates above. The fifth coordinate \(s=l-n\) writes that same map in the literal stock-H2 format. The normalization below determines the least integral parameters from the original ordinates.

## Recovering the unique primitive rows

For every positive row pack with the same ordered model and marks, write \(U=l(k+w), B'=lw,C'=ws\). Then \(U-B'=K\) and \(B'-C'=V\) are independent of the row. Its base conditions and prescribed shift therefore give \(U=S(1+ax)/a,\ B'=S(1+bx)/b,\ C'=S(1+cx)/c\). They also give \(K=S(b-a)/(ab),V=S(c-b)/(bc)\). The relation \(kws=nl(k+w)\) implies
\[
l^2=\frac{KB'C'}{VU}.
\]
Positivity gives a unique \(l\); then \(k=K/l,w=B'/l,n=V/w,s=l-n\). Comparing two possible scales \(S\) shows that their entire packs differ by one common positive rational multiplier on all five coordinates, as does their base row. Dividing by the joint gcd thus gives the unique integral pack whose joint gcd is one. Its \(K,V,S\) are smallest among all integral representations for this model and these marks. No upper bound on the marked ordinates or its primes enters the construction.

The difference between the first and third entries of \(u(x)\) is exactly \(J\), independently of \(x\). If \(D=k_0-n_0\), then
\[
(k_i-n_i)y_i=D,\qquad D^2=\frac{K(c-a)^2e}{ac^2}=\frac{V(c-a)^2d}{a^2c}.
\]
This gives an intrinsic computation without a preliminary common denominator. Write \(g_i=\gcd(u(x_i))\), so \(g_i\mid J\). For any positive integral \(D\), its raw rows are \(D u(x_i)/(Jy_i)\). All five entries of a row are integral precisely when \(y_iJ/g_i\mid D\). The primitive pack therefore has
\[
D_{\min}=\operatorname{lcm}_i(y_iJ/g_i),\qquad \operatorname{lcm}_i y_i\mid D_{\min}\mid J\operatorname{lcm}_i y_i.
\]
All integral scales \(D\) are multiples of this value. In particular every ordinate divides the single positive base-row gap, which must have at least seven distinct divisors for a six-input witness. For any prime \(p\nmid abcJ\), the valuations of \(K_{\min}\) and \(V_{\min}\) are both \(2\max_i v_p(y_i)\). A search with fixed upper bound \(K_{\max}\) can discard this model and its marked inputs once \(ac^2(\operatorname{lcm}_i y_i)^2>K_{\max}(c-a)^2e\).

## Exact controls

The independent integer verifier computes the five entries of every row, checks all four structural identities, all three progressions, the product-square identity, the base-row difference, and both determinations of \(D_{\min}\). The seven input models comprise six complete fixed fibers and the published five-input \((1,2,53)\). There are 27 positive inputs and 34 rows. For the five-input case the least parameters are \(D=69859766340,\ K=99409784714004134475,\ V=95658472083286997325\).

Run `node verify-reciprocal-converse.mjs` next to `reciprocal-converse-controls.json`. The proof uses the same R2 rows and chart identities as the earlier reciprocal work. The two accepted artifacts in the linked stock record are the original R2 and H1. The source `ReciprocalConverse.lean` is separate.
