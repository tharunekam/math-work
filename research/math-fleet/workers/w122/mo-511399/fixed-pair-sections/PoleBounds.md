# Uniform pole bounds for two prescribed inputs

Let $C'$ be the smooth product conic $s^2=g(c)=D_uD_v(1+uc)(1+vc)$ from TwoMarkedDescent.md. On a genuine Pell family the two infinity points of $C'$ are conjugate quadratic points. Any nonconstant marked section integral on infinitely many integral specializations has
$$x=p(c)+s q(c),\qquad \deg p\le12,\quad \deg q\le11.$$
For a section with $x$ rational in $c$ alone, an independent twist argument first gives an odd polynomial degree at most 15 in the residual case. In particular the sharper bound 12 above can also be used. The computations below exhaust even the larger range.

Work over algebraically closed constants. On $C'$ the section is regular away from the two infinities. The monic roots are $e_1=-ab,e_2=-ac,e_3=-bc$ and $X=abc\,x$. Let $S_0$ consist of the eight places over $0,a,b,\infty$. Adjoin $Y_i=\sqrt{X-e_i}$ to the function field of $C'$. Their product is already present, so the extension has degree $d\le4$. Outside $S_0$, all root differences are units; no two $X-e_i$ can vanish together, and the order of any zero is even by the curve equation. Thus this extension ramifies only above $S_0$. Write $S$ for that inverse image. Tame Riemann–Hurwitz gives $2g_K-2+|S|=d(|S_0|-2)=6d$.

All $Y_i\pm Y_j$ are $S$-units, since their product is $e_j-e_i$. For each of four sign choices let
$$W_{\epsilon,\eta}=\frac{Y_1-\epsilon Y_2}{Y_1+\eta Y_3}.$$
Both $W$ and $1-W$ are $S$-units. A nonconstant $W$ has height $H(W)\le2g_K-2+|S|$: apply Riemann–Hurwitz to $W$, counting the three distinct fibers at $0,1,\infty$, which are all supported in $S$. A constant has height zero.

At a pole of $x$ of order $h>0$ on $C'$, the function $c$ has a simple pole and $X$ has pole order $h+1$. At every place above it, the three $Y_i$ have equal leading terms up to sign. For exactly one sign pair the numerator is a difference with leading terms canceled and the denominator is a sum with nonzero leading term. The identity $(Y_1-\epsilon Y_2)(Y_1+\epsilon Y_2)=e_2-e_1$, with $e_2-e_1$ of pole order one, gives $\operatorname{ord}(W)=e h$ there, where $e$ is the ramification index. Summing all four heights, then summing over both conjugate poles, gives $2dh\le24d$. This proves $h\le12$. The functions $p=(x+\bar x)/2$ and $q=(x-\bar x)/(2s)$ are rational functions of $c$ regular away from infinity. At the branch points the numerator defining $q$ vanishes to at least first order in $s$. Their pole orders give the asserted degrees. Here the bar denotes the deck involution of $C'/\mathbb P^1_c$.

If $x$ lies in $\mathbb Q(c)$ and gives a residual section, $F=(1+ax)(1+bx)(1+cx)=g(c)y_0^2$. On the original line use the quadratic twist with abscissa $X'=abc g x$ and roots $g e_i$. The six marked places $0,a,b,-1/u,-1/v,\infty$ now replace the eight places above. If $\deg x=m>0$, the pole orders of $X'$ and $g(e_2-e_1)$ are $m+3$ and 3. The identical argument gives $dm\le4d(6-2)$, hence $m\le16$, and parity in $\deg(F/g)=3m-1$ forces $m$ odd.

## Finite exact enumeration over the original coefficient

For a monic squarefree part $F_a$ of $1+ax$, every odd-multiplicity root is among $a,-1/u,-1/v$. The corresponding support for $1+bx$ uses $b,-1/u,-1/v$, disjoint from the first. Both squarefree degrees are odd, so they are either one or three. Write
$$x+1/a=L F_a A^2,\quad x+1/b=L F_b B^2$$
with monic $A,B$ and $L>0$. For each degree $m\in\{1,3,5,7,9,11,13,15\}$, put $k=(m-\deg F_a)/2$ and $j=(m-\deg F_b)/2$. Reversing the polynomials at infinity gives the linear Padé condition
$$A^*(t)\sqrt{F_a^*(t)/F_b^*(t)}-B^*(t)=0\bmod t^m.$$
The reversed monic polynomials have constant term one. Any two possible pairs have cross product divisible by $t^m$, but its degree is at most $k+j<m$, so they give the same rational function. A genuine constant nonzero difference $F_a A^2-F_b B^2$ forces coprimality and hence the uniquely reduced choice. The code recovers it by rational linear algebra, rejects wrong degrees and nonconstant differences, solves for $L$, and checks the complete rational polynomial square $F/g$ by factorization.

On the six residual rank-at-most-one cases of ProductRanks.md there are exactly four positive-leading candidates for each of eight odd degrees on each model. All 192 tested polynomials fail the final square condition. Thus for **all 138** original pair-preserving families the only positive rational-in-$c$ input sections are $u,v$ and $(c-a-b)/(ab)$.

The same rank tests on all 330 choices from the eleven published five-mark triples give 321 residual twists of rank zero and nine of rank at most one. Each of the nine consists of a coefficient pair from one of the following triples, combined with the indicated two inputs: $(1,5,26)$ with $(24,17480760)$; $(1,8,28440881)$ with $(609960,20720703)$; $(5,24,3749)$ with $(7,3432)$. All their squarefree weights are one. The nine Padé enumerations test 288 polynomials and exclude every additional rational-in-$c$ section. On the 321 rank-zero families, ProductRanks.md also excludes extra sections involving $s$. This classifies constructions uniform in the parameter; individual numerical fibers may acquire additional marks. The initial eleven models come from the two full positive-input archives in ../sadowski-special-fibers/.
