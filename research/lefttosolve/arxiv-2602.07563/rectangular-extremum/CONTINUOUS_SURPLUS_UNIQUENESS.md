# A unique real zero for every continuous surplus of at least one

Fix an integer $k\ge3$. For every real $m\ge k+1$, the saturated rational matching recurrence continued in its row parameter has exactly one real numerator zero, counted with multiplicity, in the interval
$$
 1+\frac{m-k}{m(k-1)}<u<1+\frac{m-k+1}{m(k-2)},\qquad u=z/m .
$$
It is simple and is the first positive real zero. Integer $m$ gives the exponential assignment model. The extension in $m$ concerns its rational recurrence. At $m=k+1$ the second residual pole is double.

The [integer-surplus proof](ALL_SURPLUS_UNIQUENESS.md) derives tests (2), (4), (6), (7), and (8), whose numbering is retained below. The endpoint expansion used there is a finite rational identity in $m,u$ for each fixed $k$. Clearing its finitely many denominators gives a polynomial identity in $m,u$: every coefficient in $u$ vanishes for infinitely many integer $m$, so all vanish identically. In the interval here its weights and nonexceptional denominators retain their strict positive signs for real $a=m-k\ge1$. Thus the original scalar crossing criterion applies unchanged. For completeness, the [conditional residual law](../saturated-spacing-residual.md) also defines random variables for real $m>k$: its rates $s(1-s/m)$ are positive and its survival probabilities have the same bounds. Integrating up to the first residual pole gives the same rational function by the endpoint identity. Its finite positive exponential moments persist at all smaller nonnegative arguments. At $u=1$ the residual factor itself is positive and finite: only the all-zero endpoint choice survives and all its denominator factors are $(m-k)/(m-s)>0$. Thus no earlier positive numerator zero occurs. At the first pole the all-zero term diverges, and at the second the one-endpoint lower bound (2) diverges with a positive prefactor, also when the positive prefactor itself diverges at $a=1$. The original denominator is nonzero inside the open interval.

Write $K=k-1$, $x=m(u-1)$, $x_1=a/K$, and $x_T(a)=a/K+(K+a)T/[K(K-1)]$. Section (2) of the integer proof already shows the positive normalized sum $Z$ exceeds one when $\tau\ge T$, with $T=1/2$ for every real $a\ge2$. On $1\le a\le2$ take $T=3/5$ if $K\ge4$, and $T=2/3$ for $K=2,3$. The same bounds work because the bracket in (2) increases in $x$ and in $m$ at fixed $x$, and $x_T(a)$ increases in $a$. On the left $Z(x_1)=0$. It suffices to bound its logarithmic derivative strictly above zero for $x_1<x\le x_T(a)$.

## Exact interval comparisons

Fix a rational closed box $l\le a\le r$. Set $L=x_T(l)$, $R=x_T(r)$, $D=R-r/K$, $m_r=K+r+1$, $H_s=K+1-s$ and $c_s=sl-H_sL$ for $2\le s\le K$. The quantity $sa-H_sx_T(a)$ is increasing in $a$ since $x_T'(a)<1/(K-1)$ and $H_s\le K-1$. The quantity $sa-H_sx_T(a)+x_T(a)+s$ is likewise increasing. Every $c_s$ is positive, since $T<1$ and $a\ge1$. Thus throughout the box and its left $x$ interval the following are uniform bounds:
$$
 S(x)\le U:=\sum_{s=2}^K
 \frac{s(m_r-s)^2}{m_r-1}\frac{R+1}{R+s}
 \frac{1}{c_s(c_s+L+s)},\quad
 \beta(x)\ge B:=\frac2{R(R+2)} .
$$
Here $(m-s)^2/(m-1)$ increases for $m>s\ge2$, $(x+1)/(x+s)$ increases, and the true loss $S(x)$ increases in $x$ for fixed $a$. The trajectory loss in (6) is at most $D\sum H_s/c_s$. The binomial mean in (8) is at most
$$
 M=Kp/[1-(1-p)^K],\qquad p=R(m_r-1)/[m_r(1+R)],
$$
since $p$ increases in each argument, and the mean increases in $p$. It follows that any of the three strict tests suffices:
$$
 D\sum H_s/c_s<1,\quad U<B,\quad
 D^{-1}+\frac{K}{m_r-1}(K/M-1)> M\max(0,U-B).
$$
For $a\ge2$ an additional sufficient upper bound for $S/\beta$ from (7) is
$$
 \frac56\frac{l+1/2}{(l-1/2)(l+1)}
 \frac{K+r}{K-1}(1+z)(2+z),\qquad z=\frac{r+1/2}{K-1}.
$$
The rational factor evaluated at $l$ is decreasing. The analytic bounds in (7) and the preceding $a\ge K$ argument already cover every real $a\ge2$ when $a\ge K$, $a\ge16$, or $K-1\ge100(a+1)$. The remaining range lies inside $2\le a\le16$, $3\le K\le1701$, $a\le K$. The [exact rational checker](check_continuous_surplus.py) covers it with 23,695 integer-endpoint unit intervals at fixed $K$. The last display handles 23,519; the trajectory test handles 95 and the terminal mean test handles 81. None requires subdivision. On $1\le a\le2$ and $2\le K<100$, the terminal mean test covers 144 half-unit intervals and 104 quarter-unit intervals. For each fixed $K$, the program recursively bisects its full closed interval until a strict comparison succeeds.

## One to two at arbitrarily large ranks

For $K\ge100$, use $T=3/5$ and a closed rational box $[l,r]\subset[1,2]$. Put $w=100(r+T)/99$, so $Kx\le w$. Since $x(K-1)\le a+T$, writing $j=s-1$ gives
$$
 sa-H_sx\ge aj-T,\qquad sa-H_sx+x+s\ge(a+1)j+1-T.
$$
The bounds $s/(x+s)\le1$ and $(m-s)^2/(m-1)\le m-1$ in (4) imply
$$
 S/K\le U_*=(1+r/100)(1+w/100)G(l),\quad
 \beta/K\ge B_*=2/[w(2+w/100)] .
$$
Here a rational bound on the entire positive series is
$$
 G(l)=\sum_{j=1}^{10}\frac{1}{(lj-T)((l+1)j+1-T)}
      +\frac{1}{l(l+1)(10-T/l)}.
$$
For the omitted tail use the decreasing function $1/[l(l+1)(v-T/l)^2]$ and integrate from ten to infinity. Also $1/[K(x-x_1)]\ge 99/[(100+r)T]$. If $P_5(w)=\sum_{j=0}^5w^j/j!$, then the conditional mean is at most $M_*=wP_5(w)/(P_5(w)-1)$: indeed $Kp\le Kx\le w$, the function $v/(1-e^{-v})$ increases, $1-p\le e^{-p}$, and $e^w\ge P_5(w)$. Each of the boxes below has $M_*<100$. Consequently (8) divided by $K$ is bounded from below by
$$
 \frac{99}{(100+r)T}+\frac{1/M_*-1/100}{1+r/100}
             -M_*\max(0,U_*-B_*).
$$
On the 32 intervals $l=1+i/32$, $r=l+1/32$ for $0\le i<32$, the checker evaluates this rational expression. Its minimum exceeds $0.347$ and occurs on the first box. This finishes strict increase up to the cutoff at every real surplus, giving the unique simple crossing asserted above.

Reproduce with `python check_continuous_surplus.py`. The [receipt](CONTINUOUS_SURPLUS_RECEIPT.json) records the interval counts by test and depth and the minimum rational lower bound. All numerical comparisons in the certificate use exact integers and fractions.
