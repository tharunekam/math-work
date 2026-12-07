# The atom comparison stops at quadratic first-pole scale

Let $F(u)$ be the physical matching-cost transform in the normalized coordinate
$u=kz/(mn)$. Let $J$ be the fixed reference product in the
[complementary law](ALL_BOARD_COMPLEMENT.md), let $p=k!/k^k$, and write
$f(\delta)=F(1-\delta)/J(1-\delta)$. At $\delta=0$ this quotient denotes its
removable value $p$. For the nonsquare sequence of integer boards $n=k$,
$m=k+1$, the following lower bound holds at **real points inside the unit disk**:
\[
 \liminf_{k\to\infty}\frac{f(2/k^2)}{p}\ \ge\ \frac{83}{40}>2 .
\]
Consequently a certificate requiring $|f(\delta)-p|<p$ fails on these boards at
distance $2/k^2$ from $u=1$. Improving absolute-value estimates around the
same atom cannot extend that certificate to a uniform radius growing faster
than $k^{-2}$. The transform is strictly positive at the displayed real
points. This result concerns the proof method and supplies no zero of $F$.

## Positive contributions from the last three rows

Use the variables $Q_{i,d}$, $W_{i,d}$ and the terminal binomial weights from
the [first-pole proof](uniform-first-pole-neighborhood.md). Take $k\ge4$.
For these boards all $A_i=1$, so the real row parameter is $x_i=\delta$.
Write $V_{i,d}=Q_{i,d}/W_{i,d}$, and set
\[
 t_{i,d}=\delta\frac{m(i-d)}{d(m-i)},\qquad
 r_i=\frac{(i-1)(m-i)}{i(m-i+1)} .
\]
For $1\le d<i$ the row recurrence divided by its positive reference weight is
\[
 (1+t_{i,d})V_{i,d}
   = V_{i,d-1}+t_{i,d}r_i^d V_{i-1,d}.
\]
At $d=i$ the preceding-row term is zero and $V_{i,i}=V_{i,i-1}$, with
$V_{i,0}=1$. In particular, for $\delta\ge0$,
\[
 V_{i,j}\ \ge\ \prod_{\ell=1}^j(1+t_{i,\ell})^{-1}.
 \tag{1}
\]
Use $D\sim\mathrm{Bin}(k,k/(k+1))$ solely to write the exact binomial weighting.
Every tail product in formula (2) of the first-pole proof is at least one.
Retaining only its source terms $j=1,2,3$ gives
\[
 \frac{f(\delta)}p\ \ge\ 1+
 \sum_{j=1}^{3}\Pr(D\ge j)t_{k,j}r_k^j V_{k-1,j}
             \prod_{\ell<j}(1+t_{k,\ell}).
 \tag{2}
\]
Apply (1) to $V_{k-1,j}$ in all three terms. Define the resulting summands
\[
 L_{k,j}=\Pr(D\ge j)t_{k,j}r_k^j
       \frac{\prod_{\ell<j}(1+t_{k,\ell})}
            {\prod_{\ell\le j}(1+t_{k-1,\ell})}.
\]
In the $j=1$ term one can also retain the source from row $k-2$.
Indeed $V_{k-1,1}=(1+t_{k-1,1}r_{k-1}V_{k-2,1})/(1+t_{k-1,1})$.
Using (1) on $V_{k-2,1}$ gives the explicit extra contribution
\[
 E_k=\Pr(D\ge1)t_{k,1}r_k
       \frac{t_{k-1,1}r_{k-1}}{(1+t_{k-1,1})(1+t_{k-2,1})}.
\]
The first summand $L_{k,1}$ retained the numerator $1$ of $V_{k-1,1}$.
The term $E_k$ comes from the other summand of that numerator. Thus the
finite lower bound is $f(\delta)/p\ge1+\sum_{j=1}^3 L_{k,j}+E_k$.

## Limit and finite instance

At $\delta=2/k^2$ and for fixed $s=0,1,2$ and fixed $\ell$,
\[
 t_{k-s,\ell}\longrightarrow \frac{2}{(s+1)\ell},\qquad
 r_{k-s}\longrightarrow\frac{s+1}{s+2}.
\]
Also $\Pr(D\ge j)\to1$ for $j=1,2,3$. For instance,
$\Pr(D<j)=\sum_{a<j}\binom{k}{a}k^a/(k+1)^k$.
The products in $L_{k,j}$ telescope in the limit:
\[
 \lim L_{k,j}=
 \frac{2}{j}\,2^{-j}
 \frac{\prod_{\ell<j}(1+2/\ell)}{\prod_{\ell\le j}(1+1/\ell)}
 =2^{-j}.
\]
The extra contribution tends to
$2(1/2)\cdot[1(2/3)]/[(1+1)(1+2/3)]=1/5$.
Summing the limits of these four terms gives
$1+1/2+1/4+1/8+1/5=83/40$. Only finitely many terms enter this limit.

At $k=n=21$, $m=22$, $\delta=2/441$, the very same lower bound is exactly
\[
 \frac{2577887596001226331871627334782774609}
      {1286814947499082459492163365444386816}>2.
\]
A separate backward evaluation of the literal conditional holding process
gives $2.528131786683<f(2/441)/p\le2.528131786684$. Both checks use integer
arithmetic with exact division. Run the [standalone replay](check_first_pole_atom_barrier.mjs)
with Node.js. The universal obstruction follows from the finite-sum limit
above independently of the finite computation.
