# Optimizing the number of complementary traces

Fix an odd Ramsey index $k=2t+1\ge 3$ and let $m=2t$. Write $A=\binom{2t-1}{t}$ for the number of complementary pairs of $t$-subsets. For a face of size $j\ge t$ put $B_j=\binom{k+j}{j}$ and $C_j=\binom jt$. Each complementary pair can use
\[
 W=\left\lfloor\frac{B_{m-1}-1}{A}\right\rfloor
\]
arbitrary distinguishable labels. For every $D\le A W$, selecting any $D$ pair/label slots realizes $2D$ vertices with exact incidence $D$ at every coordinate while satisfying every Pascal face cap.

Indeed $B_j/C_j$ is minimized at $j=m-1$. The ratio of consecutive terms is $(k+j+1)(j+1-t)/(j+1)^2$. It reaches one precisely when $(t+1)(j+1)\ge (2t+1)t=(t+1)(2t-1)+1$. Consequently $W C_j<B_j$ throughout the layer. When $j<t$ no trace lies in the face. Integer rounding gives $AW\ge B_{m-1}-A$.

### An elementary cutoff for the actual $D=R(k,k)-1$

Let $U=\binom{2k-2}{k-1}$ and $Y=\binom{2k-8}{k-4}$. The two-parameter Pascal recursion and $R(4,4)\le18=\binom63-2$ give $R(k,k)\le U-2Y$. To see the propagation of the two saved units, start at $(4,4)$, apply Pascal in both coordinates, and use the ordinary Pascal upper bound on the adjacent lower boundary. The deficit at $(i,j)$ is at least $2\binom{i+j-8}{i-4}$ for all $i,j\ge4$. Three central steps give $U\le64Y$, since $\binom{2n}{n}/\binom{2n-2}{n-1}=4-2/n$. In particular $R(k,k)\le31U/32$.

We have $B_{m-1}=U(1-1/k)$. Also $A\le 2^{k-2}$ and $U\ge4^{k-1}/(2k-1)$, so $A/U\le(2k-1)/2^k$. For $k\ge33$, the last bound is at most $1/1056$ by induction. Since $1/33+1/1056=1/32$, it follows that
\[
 R(k,k)-1\le31U/32 \le B_{m-1}-A\le AW.
\]
The same conclusion at $k=31$ follows by direct integer evaluation. The seeded upper bound exceeds this particular uniform-label capacity at $k=29$, so the small case is significant.

This yields the trace model with the actual diagonal threshold at **every odd $k\ge31$**, using the classical small Ramsey value and elementary arithmetic. The published exponential improvement remains a second, independent asymptotic argument for the earlier simpler label choice. The constructions witness feasibility of the simultaneous binomial face and incidence constraints. They impose neither the full actual off-diagonal caps nor the colors between outside vertices.

### What the missing off-diagonal information would test

Every one-coordinate deletion of a complementary trace family contains exactly $D$ traces. Its true Ramsey cap is $R(k-1,k+1)-1$. More generally, for a maximum clique of size $m$, family $L$ of traces of width at most $t$, and $t\le j\le m$, the exact graph double count is
\[
 |L|\binom{m-t}{j-t}\le\binom mj\bigl(R(j+1,k+1)-1\bigr).
\]
A $j$-face contains at most the off-diagonal cap. A trace of size $r\le t$ belongs to $\binom{m-r}{j-r}\ge\binom{m-t}{j-t}$ such faces. This is an exact potential test with stronger input than the Pascal relaxation.

The Lean budget proof also bounds the rounding loss by a single central-square summand of Vandermonde: `(4t choose 2t) ≥ (2t choose t)^2`, and `(2t choose t) ≥ (14 choose 7) = 3432` when `t ≥ 7`. It uses the registered `R(4,4)=18` solution by @Deldor14 in upstream PR 338, executed from its original source bytes under an isolated module name.
