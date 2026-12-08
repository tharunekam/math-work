# Starting scales for compatible finite Sidon witnesses

Let $A(n)$ count the members of a Sidon set in $[1,n]$. For $k>2$, let $C_k,T_k\ge1$ be integers. Assume that each horizon $M$ admits one finite Sidon set $A\subset[1,M]$ such that
\[
 C_k A(n)\ge n^{1/2-1/k}\qquad (2<k\le M,\ T_k\le n\le M).
\]
The witnesses may depend on $M$. They satisfy the following necessary conditions.

1. Put $H=\max(T_k,4^k)$. Then $k\le256 C_k^2 H^{2/k}$. If $C_k=1$ and $k>4096$, then $T_k\ge(k/256)^{k/2}$.
2. If all $C_k=1$, then
   \[
   \limsup_{k\to\infty}\frac{T_k^{2/k}}{k\log k}\ge\frac{\log2}{8}.
   \]
   In particular no fixed $D$ can satisfy $T_k\le(Dk)^{k/2}$ for every sufficiently large $k$.

Logarithms are natural. The second assertion comes from the sharpest constant used in this note for the classical Sidon thickness estimate, due to Kevin O'Bryant. The finite proof below allows a different witness at every horizon.

## An integer form of the block argument

Divide $[1,H^2]$ into $H$ successive blocks of $H$ sites. Write $b_i$ for their occupancies and $m$ for the total size. Each pair of points in the same block gives a difference in $[1,H-1]$. Each positive difference occurs at most once in the entire set. Consequently
\[
 \sum_i b_i^2=m+2\sum_i\binom{b_i}{2}\le m+2(H-1)\le4H .
\]
Here $\binom m2\le H^2-1$ implies $m\le2H$.

Put $S_j=A(H4^j)$ for $4^j\le H$, and put $a_0=S_0$, $a_j=S_j-S_{j-1}$ for $j>0$. If $e_j$ is the sum of $b_i^2$ over the blocks newly included in that increment, Cauchy–Schwarz gives $a_j^2\le4^j e_j$. Set $F_0=S_0^2$ and $F_{j+1}=4F_j+S_{j+1}^2$. Since $2(S_j+a_{j+1})^2\le4S_j^2+4a_{j+1}^2$, induction gives
\[
 F_j+S_j^2\le4^{j+1}\sum_{i\le j}e_i .
\]
In particular $\sum_{j=0}^r S_j^2/(H4^j)\le16$ at each available depth. The accompanying Lean module proves the integer recurrence and an integer lower bound for simultaneous prefix costs.

For $0\le j<k$, the scale $n_j=H4^j$ is in $[T_k,H^2]$ and $k\le H^2$. Each term therefore costs
\[
 S_j^2/n_j\ge C_k^{-2}n_j^{-2/k}\ge(16C_k^2 H^{2/k})^{-1}.
\]
Summation proves the first assertion. In the normalized case $H=4^k$ would force $k\le4096$.

For the second assertion, there is also a discrete proof with the smaller coefficient $1/64$. At $H=4^r$, some $n=H4^j$ with $0\le j\le r$ satisfies $A(n)^2\log n/n\le32$, since $\sum_{j=0}^r1/\log(H4^j)\ge\log2/\log4=1/2$. Apply the inversion in $k$ below with $B=32$.

## Averaging all short interval translates

Fix a large horizon $M$ and its witness. Let $h=\lceil\sqrt M\log M\rceil$ and $L=\lceil\sqrt M(\log M)^2\rceil$. Define
\[
 f(t)=h^{-1}\sum_{a\in A}\mathbf1_{[a,a+h]}(t),\qquad F(v)=\int_0^v f(t)\,dt .
\]
Two translates separated by $0<d<h$ intersect in length $h-d$. At most one ordered pair of points realizes any given positive separation. This proves
\[
 \int_0^\infty f(t)^2\,dt\le m/h+(h-1)/h=1+o(1),
\]
where $m\le2\sqrt M+1$. On $[L,M]$ the inequality $A(t)\le F(t+h)$ holds, and $h/L\to0$. Hence
\[
 \int_L^M A(t)^2\,\frac{dt}{t^2}
 \le(1+o(1))\int_0^\infty\left(\frac{F(v)}v\right)^2dv
 \le 4+o(1).
\]
Indeed integration by parts gives $\int F^2/v^2=2\int(F/v)f$ and Cauchy–Schwarz yields the factor four. The boundary terms vanish since $f$ vanishes near zero and $F$ is eventually constant. The error is uniform over all witnesses.

The mass of $dt/(t\log t)$ on $[L,M]$ tends to $\log2$. Some $t$ in the interval therefore satisfies $A(t)^2\log t/t\le4/\log2+o(1)$. With $n=\lfloor t\rfloor$, the estimate changes by a factor $1+o(1)$. Fix $B>4/\log2$. Every sufficiently large horizon thus supplies $n$ with $A(n)^2\le Bn/\log n$. Choose
\[
 k=\left\lfloor\frac{2\log n}{\log\log n-\log B}\right\rfloor+1 .
\]
Then $2<k\le M$. Strictly, $n^{2/k}<\log n/B$, so $A(n)<n^{1/2-1/k}$ and $T_k>n$. Along these horizons $k\to\infty$, $n^{2/k}\sim(\log n)/B$ and $k\log k\sim2\log n$. The desired limsup is at least $1/(2B)$. Let $B\downarrow4/\log2$.

More generally, if an infinite $B_h$ set satisfies $\liminf A(n)^h\log n/n\le B_h^\ast$ and the normalized targets have exponent $1/h-1/k$, the same inversion gives $\limsup T_k^{h/k}/(k\log k)\ge1/(h B_h^\ast)$. Published choices of $B_h^\ast$ for even $h$ are given by O'Bryant.

## Provenance and scope

The short-difference count is the classical Erdős argument. Balog's Theorem 2.5 gives a block-count proof. O'Bryant obtained the explicit Sidon thickness constant $2/\sqrt{\log2}$ used here. The finite-horizon quantifiers, inversion in the exponent parameter, and integer recurrence give necessary conditions on the proposed Erdős 39 witness family. Existence of that family remains open.

* Antal Balog, additive combinatorics lecture notes, Theorem 2.5. https://www.renyi.hu/~balog/ACcourse/LectureNotes.pdf
* Kevin O'Bryant, *The Thickness of Infinite Sidon Sets* (2026). https://arxiv.org/abs/2606.28651
* Kevin O'Bryant, *On the Thickness of Infinite Generalized Sidon Sets, II* (2026). https://arxiv.org/abs/2607.23795
