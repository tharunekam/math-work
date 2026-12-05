# Pair-dependent weights force a larger cubic coefficient

For every strictly increasing ordinary integer $B_3$ sequence $0\le a_1<a_2<\cdots$ and every
\[
       D<D_\star=\frac43\left(\int_0^1
                   \frac{dx}{\sqrt{1-x^2+x^4}}\right)^2
                               =1.5501865793\ldots ,
\]
the ranks with $a_i>Di^3$ have positive lower natural density. More precisely, for each such threshold there are a fixed ratio $B>1$ and a threshold $m_0$ such that every rank interval $[m,Bm]$ with $m\ge m_0$ contains a violation of the bound. Explicit finite consequences are:

* no unit-cubic $B_3$ row of length $2^{67}$;
* no row with $a_i\le (101/100)i^3$ through $2^{69}$;
* no row with $a_i\le(3/2)i^3$ through $2^{809}$.

Here $i=1,2,\ldots$ and repetitions within each tested triple are allowed. These are bounds on the unrestricted finite search at the stated multipliers. They do not establish the conjecture at arbitrary multipliers.

The argument strengthens [ExplicitUnitCubicHorizon.md](ExplicitUnitCubicHorizon.md) by using weights on two-element representations which do not factor into one-vertex weights. A very unequal pair of ranks has more weight in the lower test while its worst-case primitive discrepancy budget is unchanged.

## Weighted pair matching on one interval of ranks

Let $n=Bm$ with positive integers $m,B$ and $B\ge2$. Suppose $a_i\le D i^3$ on $[m,n]$ for $1\le D\le2$. Put $h=m^3$ and assign every ordered pair in this interval the symmetric weight
\[
       v_{ij}=\sqrt{\frac{i^{-1}+j^{-1}}2},\qquad
       V(s)=h^{-1}\sum_{i,j=m}^n v_{ij}
                   1_{[a_i+a_j,a_i+a_j+h]}(s),\qquad H=\int V^2 .
\]
The expansion of $H$ uses the nonnegative kernel $K_h(d)=(1-|d|/h)_+/h$ at the four-term discrepancy $d=a_i+a_j-a_k-a_l$. The integer sum of the kernel is one.

In a primitive row, no positive-side value occurs on the negative side. For every fixed $d$ and fixed index in any specified coordinate, there are at most two such ordered rows, by ordinary triple uniqueness (compare the other three entries and cancel as in the companion proof). Since
\[
    v_{ij}v_{kl}\le\tfrac12(v_{ij}^2+v_{kl}^2)
             =\tfrac14(i^{-1}+j^{-1}+k^{-1}+l^{-1}),
\]
the primitive contribution to $H$ is at most $2\sum_{i=m}^n i^{-1}\le 2\log B+2/m$.

To bound the remaining rows, an old nonzero difference has a unique ordered representation by the ordinary $B_2$ consequence of $B_3$. The number of positive old gaps at most $h$ is at most $2(8D+1)h/m$. In fact for each such gap $x-y$ use the $m+1$ anchors $z=a_m,\ldots,a_{2m}$, omitting $z=y$ if necessary. The integers $x-y+z$ lie in $[1,(8D+1)h]$. For a fixed output the pair $\{x,z\}$ and the negative entry $y$ are determined: comparing two such expressions gives equal triple sums, and $y$ is absent from $\{x,z\}$. There are at most two choices when the positive entries are ordered. At least $m$ anchors per gap give the asserted count. Consequently
\[
             \sum_{i,j=m}^n K_h(a_i-a_j)
                       \le 4(8D+1)/m+n/h .
\]
For a shared row choose one of the four cross-position coincidences and sum over at most $n$ common indices. Each coefficient product is at most $1/m$. The total shared contribution is at most $4B[4(8D+1)/m+B/m^2]$. In particular
\[
                      H<2\log B+1\qquad\hbox{if }m\ge512B .       \tag{1}
\]
For example $16(8D+1)B/m\le272/512$, $4B^2/m^2\le4/512^2$, and $2/m$ fits within the remaining slack.

## Cubic deadlines and the exact integral

Use the decreasing test on the nonnegative half-line
\[
  g(s)=\begin{cases}1/\sqrt{\max(Dh,s)},&0\le s\le Dn^3,\\
                       0,&s>Dn^3,\end{cases}
       \qquad \int_0^\infty g^2=1+3\log B .
\]
As in the companion proof, replace the weighted sum $\sum v_{ij}g(D(i^3+j^3)+h)$ by its smaller continuous counterpart over $[m,n]^2$: both the weight and the test decrease when either index is enlarged to a point of its unit interval. Use symmetry and retain just $m\le u\le v\le3n/4$ and its reflection. There is no upper cutoff loss there because $2(3n/4)^3+h\le n^3$ for $n\ge2m$. Write $t=u/v$. Apart from the smoothing factor, the resulting integrand is
\[
 \sqrt D\,2\sqrt{\frac{u^{-1}+v^{-1}}2}(D(u^3+v^3))^{-1/2}\,du\,dv
       =K(t)\,dt\,\frac{dv}v,\qquad
 K(t)=\frac{\sqrt2}{\sqrt{t(1-t+t^2)}} .
\]
Cancellation of $1+t$ against the factor $1+t^3=(1+t)(1-t+t^2)$ gives the last expression. The smoothing factor is at least $1-m^3/(2v^3)$. Put $J=\int_0^1K(t)\,dt=2\sqrt2\int_0^1(1-x^2+x^4)^{-1/2}\,dx$.

The omitted triangle $0<t<m/v$ costs at most
\[
    \int_0^1 K(t)\log(1/t)\,dt
          \le\sqrt{8/3}\int_0^1t^{-1/2}\log(1/t)\,dt
          =4\sqrt{8/3}<20/3 .
\]
The upper cutoff costs $J\log(4/3)$ and smoothing costs at most $J/6$. Since $J\le2\sqrt{8/3}<10/3$ and $\log(4/3)<1/3$, the combined loss is less than $9$. It follows that
\[
        \sqrt D\int Vg\ \ge\ J\log B-9,\qquad
        DH\ge\frac{(J\log B-9)^2}{1+3\log B}\quad(J\log B>9).     \tag{2}
\]
In particular $J^2/6=D_\star$. For any $1\le D<D_\star$ choose a fixed sufficiently large $B$ so that (2) contradicts (1), then every $m\ge512B$ has a violating rank. To get positive lower natural density for a threshold $D<D_\star$, choose $D'$ strictly between $\max(D,1)$ and $D_\star$. A violation at $i$ persists at the lower threshold through $(D'/D)^{1/3}i$ by monotonicity (the $D\le0$ case is immediate). Use $m$ proportional to $N/B$ small enough that this run lies below $N$. This gives a fixed positive lower fraction, as in the preceding horizon note.

## Concrete depths

The first three terms of $(1-y)^{-1/2}$ at $y=x^2(1-x^2)$ yield
\[
  \frac{J}{2\sqrt2}\ge 1+\tfrac12(1/3-1/5)
           +\tfrac38(1/5-2/7+1/9)=1+1/15+1/105=113/105 .
\]
Thus $J>76/25>3$ and $D_\star\ge(4/3)(113/105)^2>1.544$. Write $U=\log B$. From $J>3$ and $3U>9$, (2) gives
\[
             DH\ >\ (3U-9)^2/(1+3U)>3U-19
\]
by expanding the square. Also $\log2>2(1/3+1/81)=56/81$.

For $D=1$ choose $B=2^{29}$, $m=2^{38}$. Then $U>20$ contradicts $3U-19<H<2U+1$. The final index is $2^{67}$. For $D=101/100$ choose $B=2^{30}$, $m=2^{39}$. Since $U>30\cdot56/81$, one has $3U-19>(101/100)(2U+1)$, contradicting (1). The final index is $2^{69}$.

For $D=3/2$ choose $B=2^{400}$, $m=2^{409}$, so $U>270$. The inequality
\[
    ((76/25)U-9)^2>(3/2)(2U+1)(3U+1)
\]
holds for $U\ge270$: the difference is $(151/625)U^2-(3111/50)U+159/2$, positive at 270 and increasing thereafter. Equations (1) and (2) contradict one another, and $n=2^{809}$.
