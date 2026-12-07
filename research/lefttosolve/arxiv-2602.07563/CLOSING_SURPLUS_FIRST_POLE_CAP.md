# A first-pole cap uniform through closing positive surpluses

Let $k\ge2$, $m\ge n\ge k$ and $m>k$. Write $F(u)=\mathbb E\exp[(mn/k)u C_{k,m,n}]$ and $P$ for its natural numerator, retaining all positive-population pivots. There is an absolute $c>0$ such that $P(u)\ne0$ throughout the closed disk
\[
 |1-u|\le \frac{c(m-k)}{km\,[1+\log(1+\min\{k,n(m-k)/k\})]}.                         \tag{1}
\]
Thus the actual transform has no zeros where this disk meets $|u|<1$. This covers coincident dimensions, positive or zero shorter-side surplus, and every positive longer-side surplus. For $m=k+g$ with $1\le g\le k$ the radius is at least a constant times $g/[k^2(1+\log(1+g))]$. In particular the full complex pole cap has radius $c'/k^2$ on $(k+1)$-by-$(k+1)$ boards. The exactly square case $m=n=k$ is outside this theorem.

## Removing the first U expiry exactly

Use the rational count recursion of [the reverse cap](REVERSE_COUNT_FIRST_POLE_CAP.md). Write
\[
 A=n(1-u),\quad v_0=n/k,\quad \theta=n/m,\quad w_0=v_0-\theta=\frac{n(m-k)}{km},\quad
 v=v_0-A/k,\quad w=w_0-A/k,\quad B=(n-k)/k.
\]
Let $e$ count expired U labels, $s=k-e$ the remaining population and $d$ the number of remaining labels also surviving V. Divide $F$ by $H_0(v/w)^k$, where $H_0=\prod_{s=1}^k(1-s/m)/(1-nsu/[k(n-k+s)])$; the resulting rational function is $R$. In the U process with $e<k$ the next expiry has rate $\lambda_e=Be+A(1-e/k)$ and chooses a uniform remaining label. Independently all initial V lifetimes have rate $w$. For real $A\ge0$ sufficiently small these are literal positive rates. Starting at $e=0,d=k$, the expression for $R$ is the expectation of
\[
 W= (w/v)^{\#\{\text{U expiries of doubly live labels}\}}
                         \exp[-m^{-1}\int e(t)d(t)dt].                       \tag{2}
\]
Only times before $d=0$ affect the value. The first-event recurrence has diagonal $\lambda_e+d(w+e/m)$ and off-diagonal coefficients $\lambda_e(1-d/s)$, $\lambda_e(d/s)(w/v)$, and $wd$. Thus (2) is exactly the physical rational normalization. We use complex holding densities with the unfinished holding survival factor on any finite horizon. For $|A|/w_0$ sufficiently small, every pivot with $d>0$ has positive real part, since $\Re \lambda_e\ge-|A|$, $\Re w\ge w_0-|A|/k$. The normalized boundary value at $d=0$ is one.

Before the first U expiry there is no penalty. The contribution in which every V has expired by the time of the first U is exactly
\[
 P_0(A)=\prod_{j=1}^k \frac{jw}{A+jw}.                                   \tag{3}
\]
Indeed it is $\mathbb E[e^{-A\max_i V_i}]$ by independence; ordered spacings are exponentials of the respective rates $jw$. The formula extends to $|A|/w_0$ small, and is nonzero. Distinguishing (3) is essential when $m-k$ is bounded: at fixed small positive $A/w$, its order may be a negative power of $k$.

## Bounding the contribution after the first U expiry

Set $W_0=\Re w$, $G=1+mw_0$ and $L=1+\log(1+\min(k,mw_0))$. In all intermediate estimates impose $|A|/w_0\le c_1/L$ for a sufficiently small fixed absolute $c_1$. All $C,c_2,c_3$ below are absolute and can be fixed independently of a subsequent decrease in $c_1$. Replacing all the complex V densities by their absolute values at rate $W_0$ costs at most
\[
 (|w|/W_0)^k\le \exp(C|A|^2/(kw_0^2))\le C,
\]
since $\Im w=-\Im A/k$. This comparison is made only for the contribution outside (3).

Fix the time $t$ of the first U expiry. Its density has modulus $|A|e^{-(\Re A)t}dt$. Under the real V comparison, the number of V labels still alive is $D\sim\mathrm{Bin}(k,e^{-W_0t})$. For this contribution $D\ge1$. After choosing the first U label, $d'=D$ or $D-1$ survivors are doubly live; the first mark has modulus at most one. Their residual V lifetimes remain independent exponentials of rate $W_0$ conditional on their identities. Let $T$ be the maximum of these $d'$ residual lifetimes, zero for an empty set. The observable after the first event is determined by the U process through $T$. Conditional on the V clocks, this is a fixed finite horizon. Replace subsequent complex U rates by the real rates $Be+|A|(1-e/k)$. The jump magnitudes and all holding survivals including the last are bounded by the real path measure times $e^{qT}$, $q=|A|-\Re A$. This uses $|\lambda_e|\le Be+|A|(1-e/k)$ at each jump and integrates the survival-rate discrepancy $q(1-e/k)\le q$. It requires no lower positive bound on $B$ and allows $B=0$.

Under the resulting independent real U and V laws let $W_*$ denote the modulus of the remaining marked factors and penalty. Because $e\ge1$, conditional on the entire real U path one has
\[
 \mathbb E[W_*^2\mid U]\le r^{d'},\qquad
 r=\max\{W_0/(W_0+2/m),\ |w/v|^2\}\le1-c_2/G.                       \tag{4}
\]
In fact a doubly live label with U expiry time $x$ receives penalty at least $\min(x,V_i)/m$ and pays the U mark if $x<V_i$. Its squared contribution under the V comparison integrates to at most
\[
 \frac{W_0}{W_0+2/m}(1-e^{-(W_0+2/m)x})+|w/v|^2 e^{-(W_0+2/m)x}.
\]
The sites are conditionally independent for this product upper bound. For the second inequality in (4), $W_0\asymp w_0$. Writing $h=k/m$ and $x=A/n$, $w/v=1-h/(1-x)$, so $1-|w/v|^2=h[2(1-\Re x)-h]/|1-x|^2\ge h/2$ as $|x|\le c_1/k$. Moreover $hG=(k+n(m-k))/m\ge1$.

Cauchy–Schwarz gives $\mathbb E[e^{qT}W_*]\le (\mathbb E e^{2qT})^{1/2}r^{d'/2}$. For $2q/W_0\le1/2$ the same spacing product as in (3) gives $(\mathbb E e^{2qT})^{1/2}\le C(d'+1)^{q/W_0}$, by summing logarithms and using $\sum j^{-2}<\infty$. The polynomial factor is absorbed with absolute constants:
\[
             (d'+1)^{q/W_0}r^{d'/2}\le C e^{-c_3D/G}.                      \tag{5}
\]
If $G\ge k$, bound the power by $(k+1)^{q/W_0}\le C$ using the assumption on $L$. If $G<k$, use $d'+1\le G(1+d'/G)$, $G^{q/W_0}\le C$, and reduce $c_1$ so that the second factor costs at most half of the exponential decay in (4). The cases $D=1,d'=0$ and $D=d'+1$ change the constant by an absolute factor.

These estimates also justify the complex holding integrals. For fixed V clocks the finite-time U expansion is absolutely convergent (there are at most $k$ jumps); extending it beyond a time when $d=0$ integrates to one by the conservative finite-state U evolution. One may first evaluate these expressions for positive real $A$ and then continue on a small open disk using the same real-density bounds on compact subdisks. For example, before the first event the $D\ge1$ tail decays at least $k e^{-W_0t}$; after it the maximum of at most $k$ real exponential lifetimes has an exponential moment at $2q<W_0$. These estimates give local absolute domination for each finite rank, including when $\Re A<0$. Thus (3) and the residual-after-first-event integral sum to the physical rational $R$ on the disk.

## Relative comparison to the nonzero reference

For $y=k e^{-W_0t}$ the binomial generating function and $\Pr(D\ge1)\le y$ give
\[
 \mathbb E[\mathbf1_{D\ge1}e^{-c_3D/G}]\le\min(y,e^{-c_4 y/G}).
\]
Integrating the first-event density with (5), and writing $\xi=\Re A/W_0$, yields
\[
 |R-P_0|\le C\frac{|A|}{W_0} k^{-\xi}
          \int_0^k y^{\xi-1}\min(y,e^{-c_4y/G})dy
       \le C\frac{|A|}{w_0} L k^{-\xi}.                               \tag{6}
\]
For the last integral use $|\xi|\le1/2$ up to $y=1$. Between 1 and $\min(k,G)$ the factor $y^{\xi}$ is uniformly bounded since $|\xi|L\le Cc_1$. If $G<k$, the tail from $G$ on is bounded on substituting $y=Gv$, as $G^{|\xi|}\le C$. This accounts for precisely the logarithm in (1).

On the other hand (3) gives $|P_0|\ge c_5 k^{-\Re(A/w)}$ uniformly for $|A/w|\le1/2$, using $\log|1+(A/w)/j|=(\Re(A/w))/j+O(|A/w|^2/j^2)$. The difference $|\Re(A/w)-\xi|\le C|A|^2/(k w_0^2)$ changes the power of $k$ by a bounded factor. Reduce $c_1$ finally so the right side in (6) is at most $|P_0|/2$. This proves $R\ne0$ throughout the disk $|A|\le c_1 w_0/L$. Translating $A=n(1-u)$ is exactly (1). Multiplication by $H_0(v/w)^k$ introduces no zeros: in the natural numerator the $d=0$ reference denominators cancel exactly, and the remaining $d>0$ pivots have positive real part as already checked. At $u=1$ the conclusion concerns the natural numerator. No assertion about the location of complex zeros outside (1) is needed.
