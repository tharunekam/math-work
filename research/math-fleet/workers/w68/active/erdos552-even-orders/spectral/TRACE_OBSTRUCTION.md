# The rational trace condition for a candidate leave

Let $G$ be a finite simple $k$-regular graph with no $C_4$, and let $D$ join distinct vertices with no common neighbor in $G$. Denote their adjacency matrices by $A,L$. W103's identity gives $A^2=(k-1)I+J-L$. On the rational subspace $U=\mathbf1^{\perp}$, the restriction of $A$ squares to $(k-1)I-L$. Because $A$ is loopless and its principal eigenvalue is $k$, its trace on $U$ must be $-k$.

Factor the characteristic polynomial of $L|_U$ over $\mathbb Q$ as $\prod f^{m_f}$ for monic irreducible $f$. For each factor choose a root $\eta$ and put $K=\mathbb Q(\eta)$ and $\delta=k-1-\eta$. If $\delta$ is a nonzero square in $K$, choose a square root $\beta_f$ in $K$. Then there must be integers $z_f$, for those factors only, satisfying
$$
 -k=\sum_f z_f\operatorname{Tr}_{K/\mathbb Q}(\beta_f),
 \qquad |z_f|\le m_f,\qquad z_f\equiv m_f\pmod2.
$$
If $\delta=0$, the contribution vanishes. If $\delta$ is a nonsquare, then $m_f$ must be even and the contribution also vanishes.

To prove this, take the $L$-eigenspace at $\eta$ in $U$ over $K$. Its dimension is $m_f$ since $L$ is real symmetric. The commuting matrix $A$ preserves this eigenspace. Its restriction $B$ satisfies $B^2=\delta I$. For nonsquare $\delta$, the irreducible quadratic $Y^2-\delta$ makes this a vector space over $K(\sqrt\delta)$, so the characteristic polynomial of $B$ is $(Y^2-\delta)^{m_f/2}$. For nonzero square $\delta$, $B$ diagonalizes with eigenvalues $\beta_f,-\beta_f$, hence has trace $z_f\beta_f$ with the indicated bounds and parity. The eigenspaces of all conjugate roots of $f$ and their restricted adjacency operators are conjugate because both matrices are rational. Summing the conjugate traces produces the field trace. When $\delta=0$, $B$ is nilpotent and has trace zero.

In particular, as soon as $k>0$, at least one nonprincipal leave eigenvalue must give a nonzero square with nonzero field trace. The odd-multiplicity test can hold at every eigenvalue while this necessary condition fails.

## Six nonbipartite leaves excluded inside the degree-four band

For each prime order $p$ below, take the subset $S=\{0,1,4,6\}$ of $\mathbb Z/p$. Its twelve nonzero signed differences are precisely $\pm1,\ldots,\pm6$, each once. Consider the simple circulant $D$ whose connection set consists of the remaining nonzero residues. It has degree $p-13$, exactly the required leave degree at $k=4$. It is connected because $p$ is prime, and nonbipartite because it is regular of positive degree and odd order.

Let $\zeta$ be a primitive $p$th root of unity and $F(X)=1+X+X^4+X^6$. Each nonprincipal Fourier eigenvalue $\eta_j$ of $D$ satisfies
$$
 3-\eta_j=F(\zeta^j)F(\zeta^{-j}).
$$
The Fourier sum over all nonzero residues at a nontrivial character is $-1$, and expanding the product adds four diagonal terms to the twelve signed differences. All eigenvalues on $\mathbf1^\perp$ therefore obey $\eta_j\le3$. All have even multiplicity because $j$ and $-j$ are distinct Fourier modes with the same real eigenvalue.

For $K^+=\mathbb Q(\zeta+\zeta^{-1})$, the norm of $3-\eta_j$ is the positive integer $\prod_{a=1}^{p-1}F(\zeta^a)=\operatorname{Res}(\Phi_p,F)$, independent of $j$. Each row gives the exact determinant of multiplication by $\Phi_p$ on the six-dimensional quotient $\mathbb Q[X]/F$ in ascending power basis. The degrees of $\Phi_p$ and $F$ are even, so this determinant has the same sign as the displayed resultant.

| $p$ | Leave degree | Norm | Integer square root rounded down |
| --- | --- | --- | --- |
| 29 | 16 | 1,230,007 | 1,109 |
| 31 | 18 | 6,098,507 | 2,469 |
| 37 | 24 | 69,728,573 | 8,350 |
| 41 | 28 | 1,166,298,383 | 34,151 |
| 43 | 30 | 2,648,991,523 | 51,468 |
| 47 | 34 | 19,343,925,737 | 139,082 |

Every norm lies strictly between consecutive integer squares. Consequently no $3-\eta_j$ is a square even in $K^+$, hence none is a square in its subfield $\mathbb Q(\eta_j)$. All nonprincipal trace contributions vanish. The trace condition would force $k=0$, contradicting $k=4$. This excludes every graph with one of the six prescribed leaves. Other leaves at the same orders remain possible.

The standalone Python certificate computes each integer norm by fraction-free elimination, checks the strict square bounds, and recomputes all 325 unordered pair codegrees for the projective plane incidence graph on 26 vertices. The latter realizes the bipartite exceptional case with signed eigenvalue $-4$. ProjectiveThree.lean provides a second description of that incidence matrix. LeaveEigenvalue.lean states the spectral implications for a simple eigenspace and an odd determinant.

[W103 adjacency-square identity](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/ADJACENCY_RANK.md)
