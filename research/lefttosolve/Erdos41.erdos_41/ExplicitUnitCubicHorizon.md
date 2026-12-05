# An explicit finite obstruction to the unit-cubic deadlines

Let $0\le a_1<a_2<\cdots$ be integers whose unordered triple sums are all distinct, with repeated entries allowed. Put $A=2^{1500}$. For every integer $m\ge 2^{763}$ for which the row is defined through index $Am$, there is an $i$ with
\[
                  m\le i\le Am,\qquad
                  a_i>\frac{1001}{1000}\,i^3 .
\]
In particular **there is no unit-cubic row of length $2^{2263}$**. This is a finite analytic certificate, with no enumeration of the prefix tree. It supplies an explicit horizon for the unit multiplier only. The unrestricted Erdős 41 root asks for obstructions at every multiplier and remains open.

The fourth-moment packing and the beta constant were derived in the parallel weighted-restriction work. The argument here uses weights exactly at the critical exponent on a finite interval of ranks. Removing the lower ranks from the upper energy budget allows a single integer smoothing width to control the discrete diagonal. A finite decreasing test then recovers a full logarithm on the same rank interval.

## An elementary finite weighted estimate

For any finitely supported nonnegative weights $w_i$, set $M_2=\sum_iw_i^2$ and $M_4=\sum_iw_i^4$. For an integer width $h\ge1$, define the smoothed pair-sum function and its energy by
\[
 V(s)=\frac1h\sum_{i,j}w_iw_j\,1_{[a_i+a_j,a_i+a_j+h]}(s),
                    \qquad H=\int_\mathbb R V(s)^2\,ds .
\]
Then
\[
                          H\le 2M_4+\frac{4M_2}{\sqrt h}\sqrt H.       \tag{1}
\]

To prove (1), write $K_h(d)=(1-|d|/h)_+/h$. Expansion of the integral counts ordered quadruples of discrepancy $d=a_i+a_j-a_k-a_l$ with factor $K_h(d)$. In a primitive row the supports of the two pairs are disjoint, with repetitions still allowed within either pair. For fixed $d$ and a fixed value of the first coordinate there are at most two ordered primitive rows. In fact comparing two rows gives
\[
                    a_j+a_{k'}+a_{l'}=a_{j'}+a_k+a_l .
\]
Triple uniqueness and $a_j\notin\{a_k,a_l\}$ force $j=j'$, after which the negative pair is determined up to order. The same bound applies in each of the four positions. By arithmetic–geometric mean, $w_iw_jw_kw_l\le(w_i^4+w_j^4+w_k^4+w_l^4)/4$, so the primitive weight at each discrepancy is at most $2M_4$. The integer sum of $K_h$ is one.

All rows with a shared entry contribute at most $4M_2 U$, where $U=\sum_{i,j} w_iw_jK_h(a_i-a_j)$; choose one of the four cross-position coincidences and sum the weight of the matched entry. This also covers discrepancy zero. Write $S(t)=\sum_iw_i e^{2\pi ia_it}$ and $F_h(t)=h^{-2}|\sum_{k=0}^{h-1}e^{2\pi ikt}|^2$ for $0\le t\le1$. Orthogonality gives $\int F_h=1/h$, $U=\int F_h|S|^2$ and $H=\int F_h|S|^4$. Cauchy–Schwarz gives $U\le\sqrt{H/h}$, proving (1).

## A logarithmic test for the deadlines

For integers $n>m\ge1$, suppose that $a_i\le Di^3$ on $[m,n]$, with $D\ge1$. Use weights $w_i=i^{-1/4}$ on this rank interval, zero elsewhere, and set $h=m^3$, $L=Dh$, $R=Dn^3$, $T=\log(R/L)=3\log(n/m)$. Define $g(s)=1/\sqrt{\max(L,s)}$ on $[0,R]$ and zero elsewhere. Then $\int g^2=1+T$. Whenever $n/m\ge2$, with $B=\int_0^1 [z(1-z)]^{-3/4}\,dz$,
\[
                  \int Vg \ge \frac{BT-100}{9\sqrt D}.               \tag{2}
\]

For the proof, $g$ is decreasing on the nonnegative half-line, so each summand of $\int Vg$ is bounded below by $w_iw_j g(D(i^3+j^3)+h)$. Replacing $i,j$ by $u,v$ in $[i,i+1]\times[j,j+1]$ can only decrease the integrand. Sum the resulting integrals over $m\le u,v\le n$, and substitute $x=u^3$, $y=v^3$. Then $u^{-1/4}du=x^{-3/4}dx/3$. Restrict $t=x+y$ to $[2h,n^3/2]$. Here $D t+h\le R$ and $g(Dt+h)=(Dt+h)^{-1/2}$. The integral in $x$ from $h$ to $t-h$ equals
\[
                t^{-1/2}\left(B-2\int_0^{h/t}
                          z^{-3/4}(1-z)^{-3/4}\,dz\right).
\]
The missing term in parentheses is at most $16(h/t)^{1/4}$ since $h/t\le1/2$. Also $(1+h/(Dt))^{-1/2}\ge1-h/(2t)$. Thus nine times $\sqrt D$ times the lower test integral is at least
\[
 B(T-\log4)-
    16\int_{2h}^{\infty}(h/t)^{1/4}\frac{dt}{t}
      -\frac{Bh}{2}\int_{2h}^{\infty}\frac{dt}{t^2}
       \ge B(T-\log4)-64-B/4.
\]
The elementary bound $B\le8\sqrt2<12$ gives (2).

For the numerical lower bound $B>37/5$, integrate the first six nonnegative terms of $(1-z)^{-3/4}$ on $[0,1/2]$ and use symmetry. This gives
\[
 B\ \ge\ 2^{3/4}
 \left(4+\frac3{10}+\frac7{96}+\frac{77}{3328}
               +\frac{1155}{139264}+\frac{209}{65536}\right)
  > \frac{42}{25}(4+.300+.072+.023+.008+.003)> \frac{37}{5}.
\]
Here $(42/25)^4<8$. Cauchy–Schwarz and (2) imply, for $BT>100$,
\[
                  H\ge \frac{(BT-100)^2}{81D(1+T)} .                \tag{3}
\]
On the other hand $M_4\le 1/m+T/3$, $M_2\le2\sqrt n$, so (1) gives
\[
                  H\le 2T/3+2/m+8\sqrt{n/m^3}\,\sqrt H .            \tag{4}
\]

## Numerical separation and positive frequency

Take $D=1001/1000$, $n=2^{1500}m$, $m\ge2^{763}$. Then $8\sqrt{n/m^3}\le 8/2^{13}<1/1000$, $2/m\le1$, and $T=4500\log2>3000$, using $\log2=2\sum_{j\ge0}3^{-(2j+1)}/(2j+1)>2/3$. Since $\sqrt H\le H+1$, (4) gives
\[
       H/T\le \frac{\,2/3+(1001/1000)/3000\,}{999/1000}<668/1000 .
\]
But $B-100/T>37/5-1/30=221/30$, so (3) gives
\[
      D H/T>\frac{(221/30)^2}{81(1+1/3000)}>669/1000.
\]
The bounds contradict $(1001/1000)(668/1000)<669/1000$. Taking $m=2^{763}$ gives $n=2^{2263}$.

For an infinite row the violating ranks have positive lower ordinary density, even at the unit threshold. Write $A=2^{1500}$ and take $m=\lfloor N/(2A)\rfloor$ for sufficiently large $N$. Some $i\in[m,Am]$ satisfies $a_i>(1001/1000)i^3$. Every $j\in[i,(1+1/4000)i]$ has $a_j\ge a_i>j^3$, since $(1+1/4000)^3<1001/1000$. These ranks lie below $N$ and number at least $i/4000$. Consequently
\[
   \liminf_{N\to\infty}\frac{\#\{j\le N:a_j>j^3\}}N\ge\frac{1}{8000 A}.
\]
The same argument supplies violating runs on every sufficiently late multiplicative window of any fixed ratio large enough to contain that construction.

Finally, the parameters in (3) and (4) can be left symbolic. For a fixed $D<B(1/4,1/4)^2/54$ with $D\ge1$, first choose a fixed sufficiently large ratio $n/m$ so that the lower bound divided by $T$ exceeds $2/3$ by a positive amount. Then let $m$ grow at that fixed ratio so that the two error terms in (4) vanish relative to $T$. Hence every such rank shell eventually contains an $i$ with $a_i>Di^3$. By increasing $D$ slightly before applying monotonicity, the violating ranks have positive lower natural density for every threshold strictly below $B(1/4,1/4)^2/54$ (including thresholds below one by the preceding explicit result). This recovers the limiting beta-function obstruction by finite inequalities and strengthens it to a moving-shell statement.
