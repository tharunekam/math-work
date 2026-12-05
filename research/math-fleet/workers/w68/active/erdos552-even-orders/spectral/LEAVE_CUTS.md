# Cuts of the codegree-zero graph

For a finite simple $k$-regular graph $G$ without a four-cycle, let $n$ be its order and $D$ its codegree-zero graph. Two different vertices are adjacent in $D$ exactly when they have no common neighbor in $G$. The graph $D$ is $r$-regular, where $r=n-1-k(k-1)$. Assume $n>0$.

For $S\subseteq V$, put $t=|S|$, $b_v=|N_G(v)\cap S|$, and let $e_D(S)$ count edges of $D$ with exactly one endpoint in $S$. Then

$$
 e_D(S)=\frac{(r-k+1)t(n-t)}{n}
           +\sum_v\left(b_v-\frac{kt}{n}\right)^2.
$$

**Proof.** Let $A,L$ be the adjacency matrices of $G,D$. The codegree bound gives $A^2=(k-1)I+J-L$. Multiplying on both sides by the indicator vector of $S$ gives $\sum_v b_v^2=(k-1)t+t^2-2|E(D[S])|$. Handshaking in $D$ gives $e_D(S)=rt-2|E(D[S])|$, while $\sum_v b_v=kt$. Subtracting the square of the mean and substituting $k^2-n=k-1-r$ gives the formula.

### Minimum cuts in every target band

If $k\ge2$, $c\ge0$ and $n\ge(k+c+1)^2$, then $r\ge3k$ and $n\ge9$. For $2\le t\le n-2$,

$$
 e_D(S)\ \ge\ \frac{(r-k+1)t(n-t)}n\
 \ge\ (r-k+1)\frac{2(n-2)}n\ >\ r .
$$

The final inequality uses $r-k+1>2r/3$ and $2(n-2)/n>3/2$. Every singleton cut has exactly $r$ edges. Therefore $D$ is connected, its edge-connectivity equals its degree, and every minimum edge cut isolates a single vertex. The conclusion holds throughout the band and does not require even $k$.

### Integral refinement and its limitation

Write $kt=na+q$ with $0\le q<n$. Since every integer $x$ satisfies $x(x-1)\ge0$,

$$
 n e_D(S)=(r-k+1)t(n-t)+q(n-q)
          +n\sum_v (b_v-a)(b_v-a-1).
$$

This follows by expanding both sides. The rounded lower bound is attained precisely when every $b_v$ is either $a$ or $a+1$. Its parity equals $rt$ modulo $2$ since the remaining summands are even. Explicitly the rounded bound is $(r-k+1)t-t^2+na^2+q(2a+1)$, which equals $rt$ modulo $2$ using $na+q=kt$.

The rounded lower bound is consistent with the universal upper bound $r\min(t,n-t)$ for all $k\ge2$, $r\ge k-1$. By symmetry assume $0\le t\le n/2$. If $kt\le n$, substitution gives exactly $rt-t(t-1)$, the lower bound from simplicity of $D[S]$. This computation also applies at $kt=n$, where $q=0$. If $kt\ge n$, then $q(n-q)/n\le n/4\le kt/4$ and the other term is at most $(r-k+1)t$. Their sum is at most $rt$ since $k\ge2$. Thus the closed formula and the degree cap alone cannot yield a numerical contradiction for any in-band order. They do exclude whole classes of proposed leaves, including any graph having a non-singleton cut of size at most $r$.

W103's earlier cut and expansion bounds use incidence counts in the original graph. This calculation concerns the specific regular leave. [W103 graph cut estimates](https://github.com/tharunekam/math-work/blob/6e263630bceae45b59bd0ccbd479e9c6a38a382e/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/GraphCut.lean) · [W103 adjacency-square identity](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/ADJACENCY_RANK.md)
