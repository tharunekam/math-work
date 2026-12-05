# Two projective coordinates with the full sign at prime levels

For each odd prime $p$, the original signed group $G=\mathrm{SL}_2(\mathbb F_p)$ has a transitive action on a set of $m=2p(p\pm1)$ points in which every nonidentity matrix fixes at most four points. The central matrix $-I$ fixes none. Combining this action with the established initial growth in the actual four generators gives the following consequences for their word metric, where $\phi=(1+\sqrt5)/2$.

1. For every $\varepsilon>0$ an integer $k$ independent of $p$ suffices to reconstruct **all original signed word distances** truncated at $r+1$, simultaneously for every target matrix, from $k$ Schreier distance tables, whenever $r\le(1-\varepsilon)\log_\phi m$. In fact any fixed $k>3/(2\varepsilon)$ works with probability tending to one for $k$ independent uniformly sampled starting states.
2. Distances between independent uniform states of this signed action have a two-sided exponential concentration window of bounded width about $\log_\phi m$. For all but an $O(\phi^{-K})$ fraction of starting states, every pair of consecutive projected spheres is strictly increasing through $\lfloor\log_\phi m\rfloor-K$.
3. Whenever $4|B_r(G)|<m$, the full original signed ball has the exact deterministic characterization $g\in B_r(G)$ if and only if $d_X(x,gx)\le r$ for every state $x\in X$.

The growth and distance claims in item 2 concern the smaller Schreier graphs. Item 1 recovers the indicated distances in the original group itself. These claims leave the later consecutive differences of the original spheres open.

## The detecting action

If $p\equiv3\bmod4$, choose the diagonal split torus $T$ of order $p-1$. The base set $G/T$ embeds equivariantly into the ordered pairs of distinct rational projective lines by following the lines of the two standard basis vectors. If $p\equiv1\bmod4$, choose a nonsquare $d$ and the torus
\[
 T=\left\{\begin{pmatrix}a&db\\ b&a\end{pmatrix}:a^2-db^2=1\right\}
\]
of order $p+1$. It is the norm-one group in $\mathbb F_{p^2}^\times$ and the stabilizer of the line with affine coordinate $\sqrt d$. Thus $G/T$ embeds equivariantly into $\mathbb P^1(\mathbb F_{p^2})$; its image is the nonrational points by the matching cardinalities. Both tori are cyclic and have order $2\bmod4$. Let $H=T^2$ be the index-two subgroup of squares. It has odd order, and $X=G/H$ is the equivariant double cover of $G/T$ of size $m=2|G|/|T|$.

Any noncentral matrix acts as a nonidentity fractional linear transformation over $\mathbb F_{p^2}$ and has at most two eigendirections. It fixes at most two ordered pairs of distinct rational lines in the split case, or two nonrational lines in the nonsplit case. Each base point has just two lifts, giving the bound of four. Since $-I$ is central and is absent from $H$, it fixes no coset of $H$. This sign check is why one chooses the torus according to the residue of $p$ modulo four.

## Reconstructing actual distances

Give $X$ its Schreier graph for the original four generators, writing $\ell(g)$ for the exact signed group length. If $A$ is *any* subset of $G$ and $g\notin A$, the set of $x$ for which $gx\in Ax$ has size at most $4|A|$: each possible equality $gx=ax$ fixes $x$ under the nonidentity $a^{-1}g$. With $A=B_d(G)$ this proves the deterministic characterization. In the other direction, $d_X(x,gx)\le\ell(g)$ always.

The universal integral word count gives $|B_d(G)|\le C\phi^d$. Choose uniform independent $x_1,\ldots,x_k$. For any $d\le r$ and $g\notin B_d(G)$, the probability that every state incorrectly permits distance $d$ is at most $(4C\phi^r/m)^k$. A union bound over at most $(r+1)|G|$ choices gives failure probability at most
\[
 (r+1)|G|\left(4C\phi^r/m\right)^k.
\]
Since $|G|\asymp m^{3/2}$, this goes to zero under the parameters in item 1. On success the simultaneous exact identity is
\[
 \min(\ell(g),r+1)=\min\!\left(r+1,\max_{1\le i\le k}d_X(x_i,gx_i)\right)
 \qquad(g\in G).
\]
The same proof with $k=O(\log p)$ reaches $\lfloor\log_\phi m\rfloor-K_0$ for a sufficiently large absolute constant $K_0$.

## Projected balls and their growth window

Write $N_d=|B_d(G)|$. In the range $d\le\log_\phi m+O(1)$ the established full signed congruence estimate gives $N_d\asymp\phi^d$ and
\[
 N_{d+1}-2N_d+N_{d-1}\gg\phi^d .
\]
Indeed $\log_\phi m=(2/\log\phi)\log p+O(1)$, with $2/\log\phi\mathrel{<}5.3374$, strictly inside the rigorously established original prefix. Small fixed radii use the exact integral word counts.

For a starting state $x$, put $E_x(d)=N_d-|B_d(G)x|$. This deficit is bounded by the number of unordered coincidences within $B_d(G)x$. The fixed-point bound yields $\mathbb E_x E_x(d)\le2N_d^2/m$, with the outer expectation over uniform $x$. Markov's inequality and a geometric sum show that except on a set of probability $O(\phi^{-K})$, all the deficits up to $\log_\phi m-K+1$ are smaller than $\delta\phi^d$, for a sufficiently small fixed $\delta>0$. Subtract the consecutive projected ball counts twice to see that their sphere difference is
\[
 N_{d+1}-2N_d+N_{d-1}-E_x(d+1)+2E_x(d)-E_x(d-1)>0.
\]
At radius zero the analogous calculation uses the empty radius-minus-one ball.

For the distance tails put $R=\lfloor\log_\phi m\rfloor$ and $N=N_R\asymp m$. For $y\in X$ write $w_x(y)=\#\{a\in B_R(G):ax=y\}$. Counting ordered coincidences gives
\[
 \mathbb E_x\sum_y w_x(y)^2\le N+4N^2/m\ll m.
\]
If $|B_R(G)x|<\delta m$, Cauchy–Schwarz forces the sum on the left to exceed $N^2/(\delta m)$. Thus the probability of such a small projected ball is $O(\delta)$. Uniform expansion of the original congruence Cayley graphs passes to these Schreier spaces, since functions on each coset space lift to coset-constant functions on the group. After $O(\log(1/\delta))$ more steps, a ball containing $\delta m$ states misses at most $\delta m$: first expand to half of the space, then apply the expansion inequality to the remaining complement. Averaging over uniform $x,y$ gives $\mathbb P(d_X(x,y)>R+t)\le C'e^{-ct}$ with absolute positive constants. The opposite tail follows directly from $|B_{R-t}(G)x|\le C\phi^{R-t}$.

[Original signed congruence prefix](https://github.com/tharunekam/math-work/blob/59de2f44ca3c76f0bc1eb1c77922797126afeaf0/research/math-fleet/workers/w248/geometry/lyapunov-prefix.md) · [All-modulus expansion applied to the original marking](https://github.com/tharunekam/math-work/blob/24774cb5b1d74bdf18d5fcc7e289a2a01a2313a4/research/math-fleet/workers/w248/geometry/uniform-stride-unimodality.md) · [Related Sarnak–Xue amplification for other projective actions](https://arxiv.org/abs/1905.11165)
