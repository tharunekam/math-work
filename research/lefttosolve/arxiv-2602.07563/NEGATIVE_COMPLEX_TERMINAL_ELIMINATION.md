# Relative elimination of terminal gaps at complex negative matching tilts

Use the physical growth-rank matching transform $F_{k,m,n}(-mB)$ and the notation of [the ordered endpoint theorem](NEGATIVE_TILT_ORDERED_ENDPOINTS.md). Fix $c_0>0$, $B_*>0$ and a real reference $B_0\in[B_*,1]$, with $k/m\le1-c_0$. Write $b=n-k\ge0$. Consider the ordered physical age integral on its straight real time contour. After fixing the bulk gaps $(G_s)_{s>J}$, let $L=T_{J+1}$ be the last bulk time, $X_s=(b+s)/m$, $A_B(t)=Bt+\int_0^tX$, $K_B(t)=1+\int_0^t X(v)e^{A_B(v)}dv$, and $D_s(B)=b+(1+B)s$. The conditional terminal integral is the remaining $J$-dimensional integral with all bulk-only factors removed. Denote it by
\[
 I_J(B)=\int_{\mathbb R_+^J} e^{-\sum_{s\le J}D_s(B)G_s}\prod_{j\le J}K_B(T_j)\prod_{s\le J}dG_s.                 \tag{1}
\]
This observable depends on the fixed bulk. In particular it retains the contribution from the bulk to the last $J$ one-site factors. The entire physical integrand after this integration is a positive normalization constant times $I_J(B)e^{-\sum_{s>J}D_s(B)G_s}\prod_{j>J}K_B(T_j)$.

There is a $\delta_0>0$ depending only on $c_0,B_*$ such that for any fixed $0<\delta\le\delta_0$ and every sequence $J\to\infty$, $b+J=o(k)$ satisfying
\[
   J\left(\frac{b+J}{b+k}\right)^{(1-\delta)/(1+B_0)}\longrightarrow0,          \tag{2}
\]
the following conclusions hold. With probability tending to one for the bulk marginal of the actual real physical integral at $B_0$, $K_B(t)$ has modulus at least $1/2$ simultaneously for $0\le t\le L$ and $|B-B_0|\le\delta$. In that probability space,
\[
 \sup_{|B-B_0|\le\delta}
 \left|\frac{I_J(B)\prod_{s\le J}D_s(B)}{K_B(L)^J}-1\right|\ \xrightarrow{\mathsf P}\ 0.             \tag{3}
\]
The ratio can be defined arbitrarily on the exceptional event where its denominator vanishes somewhere in the disk. In particular, with probability tending to one, the exact integrated terminal factor for that fixed bulk is nonzero on the entire closed complex disk. At exact saturation, for every fixed $0<\eta<1/3$ one can choose a fixed $\delta>0$ so that $J\le k^{1/3-\eta}$ and $J\to\infty$ suffice, uniformly through $B_0=1$. The probability in (3) refers to the real bulk, and the theorem gives no lower bound on its integrated complex contribution.

## Deterministic estimate for every fixed bulk with $K_B(L)\ne0$

Fix a complex $B$ in the disk, with $\delta\le\min(B_*/2,1/50)$ and $(b+J)/m\le1/50$. Set $H=e^{A_B(L)}/K_B(L)$ and $d_a=X_a/(B+X_a)$. For every $j\le J$ the same finite integration by parts as in the real calculation gives
\[
 \frac{K_B(T_j)}{K_B(L)}=1-Hd_J+H\sum_{a=j+1}^J(d_a-d_{a-1})e^{A_B(T_a)-A_B(L)}+Hd_j e^{A_B(T_j)-A_B(L)}.                   \tag{4}
\]
The identity holds without ordering any complex quantities; the time variables remain ordered real numbers. The sum of the absolute coefficients of the nonconstant marked terms is at most $C|H|(b+J)/m$. Indeed $|d_j|\le C(b+j)/m$ and $|d_a-d_{a-1}|=|B|/[m|B+X_a||B+X_{a-1}|]\le C/m$, where $C$ depends on $B_*$. Also $|Hd_J|\le C|H|(b+J)/m$.

For selected nonconstant marks, let $N_s$ be the number at or beyond $T_s$. Exact integration of their product against the normalized baseline exponential integrand multiplies the coefficient by
\[
          \prod_{s=1}^J \left(1-N_s(B+X_s)/D_s(B)\right)^{-1}.                \tag{5}
\]
The integrals converge absolutely because the real part of the remaining rate is at least $(b+s)(1-s/m)$ for this positive-real-part mark. Uniformly in $B_0$ and the disk,
\[
   s|B+X_s|/|D_s(B)|\le (B_0+2/50)/(1+B_0-1/50)\le 0.53.
\]
For $0\le x\le1$, convexity gives $-\log(1-0.53x)\le d x$, where $d=-\log(0.47)<1$. The modulus of (5) is therefore at most $\exp[d\sum_s N_s/s]$. Each marked site $j$ contributes at most $d\sum_{s=j}^J1/s\le d(1+\log(J/j))$ to the exponent. Its cost is at most $e^d(J/j)^d$, independently of all other marks. Expand the first term in (4) as $1+(-Hd_J)$. The all-ones choice integrates to one. Sum the positive majorant for all other choices using $\sum_{j=1}^J(J/j)^d\le J/(1-d)$. This proves the deterministic relative bound
\[
 \boxed{\ \left|\frac{I_J(B)\prod_{s\le J}D_s(B)}{K_B(L)^J}-1\right|
       \le \exp\left(C|H|J\frac{b+J}{m}\right)-1.\ }                        \tag{6}
\]
The prefactor is a physical bulk-dependent quantity. In arbitrarily long exceptional bulk configurations $K_B(L)$ can approach zero, so the bound explicitly retains $H$.

## A high-probability envelope on the prefix

Use the positive real mark coupling of the ordered endpoint theorem at $B=B_0$, writing $u_a=(b+k)/(b+a)$. There exist fixed $q<1$ and $C<\infty$, depending only on $c_0,B_*$, such that, if $J\to\infty$,
\[
       T_a\le q\log u_a+C\quad\hbox{for every }a\ge J                         \tag{7}
\]
with probability tending to one. We include details because fixed constants in this event are needed for a fixed complex disk.

First apply the crude dominance $T_a\le\sum_{s=a}^k E_s/(b+s)+\sum_s E_s/(m-s)$ for $a\ge\max(1,\lfloor J/2\rfloor)$. The centered maximum for the first sum has variance bound $4\sum_{s\ge\lfloor J/2\rfloor}s^{-2}=o(1)$ by the maximal inequality. The second sum has bounded mean and variance $O(1/k)$. Thus $T_a\le\log u_a+C_1$ simultaneously with probability tending to one, for fixed $C_1$. On this time-only event $A_{B_0}(T_a)\le B_0\log u_a+C_2$ on the same range. Indeed for every $i$, $\min(T_i,T_a)\le\log u_i+C_1$ by the direct bound for $i\ge a$ and by $T_a\le\log u_a+C_1\le\log u_i+C_1$ for $i<a$. The estimates on the sum of the logs and the factor $bT_a/m$ are those proved in the ordered endpoint theorem.

For each $s\ge J$ at least $s/2$ site indices $a$ satisfy $s/2\le a\le s$. As in the real bootstrap, each then has conditional probability at least a fixed $p>0$ to mark before $T_s$. The earlier coefficient mass is at least $B_*/(B_*+2)$; the later weighted mass is at most $d_s e^{A_{B_0}(T_a)}\le C_3 [(b+s)/(b+k)]u_a^{B_0}\le2C_3$. The marks are independent conditional on the times. Thus $N_s\le(1-p/4)s$ simultaneously for $s\ge J$ with probability tending to one, by summing $e^{-p s/16}$ from $J$. Put $\gamma=pB_*/8$. For $s\ge J$ with $b+s\le\gamma m$, the corresponding rates are at least $b+(1+\gamma)s$. The gaps with $b+s>\gamma m$ have total at most $(c_0\gamma m)^{-1}\sum_s E_s$, which is bounded by a fixed constant with probability tending to one since $k^{-1}\sum_s E_s\to1$ in probability. The centered sums of $E_s/[b+(1+\gamma)s]$ over the remaining ranges can be bounded using all $s\ge a$ (the uncentered summands are positive), and their centered maximal error tends to zero as in the first step. Integral comparison proves (7) with $q=1/(1+\gamma)$ and a fixed $C$.

On a prefix satisfying (7) for every $a\ge J+1$, $X(t)\le C_4 e^{-t/q}$ through time $L$: if $s$ labels survive until $T_s\ge t$, then (7) gives $(b+s)/(b+k)\le e^{(C-t)/q}$. The factor $(b+k)/m$ is bounded by two. Thus $\int_0^L X\le q C_4$. For $B$ in a sufficiently small fixed disk,
\[
 |K_B(t)-K_{B_0}(t)|\le C_4 e^{qC_4}|B-B_0|
                   \int_0^\infty v e^{-(1/q-B_0-\delta)v}dv,
      \qquad 0\le t\le L .                                                  \tag{8}
\]
Choose $\delta_0>0$ so that $1/q-1-\delta_0>0$, the right side at $\delta_0$ is less than $1/2$, and the deterministic disk constraints above hold. This choice works uniformly up to $B_0=1$. Since $K_{B_0}(t)\ge1$, the required lower bound follows. This statement depends only on the prefix; the estimates for the full real integral therefore apply to its real bulk marginal.

## Relative convergence

The sharper tightness theorem (1) of the ordered endpoint proof gives
\[
       L\le (1+B_0)^{-1}\log((b+k)/(b+J))+O_{\mathsf P}(1).
\]
On the high-probability event above, $\int_0^L X\le qC_4$ and $\inf_{|B-B_0|\le\delta}|K_B(L)|\ge1/2$. Consequently
\[
  \sup_{|B-B_0|\le\delta}|H|=
       O_{\mathsf P}\!\left(((b+k)/(b+J))^{(B_0+\delta)/(1+B_0)}\right).
\]
Since $(b+k)/m\le2$, (2) makes the exponent in (6) tend to zero in probability uniformly on the disk. This proves (3). At $b=0$, putting $p=1/3-\eta$ yields the sufficient condition $p<(1-\delta)/(2+B_0-\delta)$, which holds uniformly in $B_0\le1$ upon taking $\delta$ small enough. The finite terminal integral is holomorphic throughout this disk by (4)–(5). An upper bound on the absolute integrated error under the real bulk measure would still need comparison with the amplitude of the complex bulk integral before yielding finite-board complex nonvanishing.

## An exactly integrated exceptional prefix

Uniformity over all real bulk prefixes already fails for one terminal gap. At $b=0$, take $J=1$, set every bulk gap except $G_2=L$ to zero, and keep $m>k\ge2$. Here $X_2=2/m$ on the only positive bulk gap. Direct integration gives
\[
 D_1(B)I_1(B)=K_B(L)+\frac{e^{A_B(L)}}{m-1}
 =\frac{B+[(B+2)/(m-1)]e^{(B+2/m)L}}{B+2/m}.
\]
For any fixed $B_0>0$ and all sufficiently large $m$, this expression has a zero at $B=B_0+i y$ for a choice of real $L>0$ and $0<y\le 2\pi B_0/\log m$. Set $L=\log|(m-1)B/(B+2)|/(B_0+2/m)$, and choose $y$ by continuity to make $yL-\arg(B/(B+2))=\pi$. At zero the left side vanishes; at the stated upper bound it tends to $2\pi$. At this zero $K_B(L)=-e^{A_B(L)}/(m-1)\ne0$, so the relative error equals one. Ordered gap vectors with strictly positive bulk gaps can approach this one. This gives a direct obstruction to any deterministic uniform relative error below one on the full bulk cone, even after the final integral has been performed.
