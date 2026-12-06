# Stability of scaled Toeplitz distance matrices and their determinant factor

Write $A=D+\Delta$, $D_{ij}=|i-j|$, $\Delta_{ij}=\delta_{|i-j|}$, $\delta_d=f(d)-d$, and $L=\sum_d\delta_d^2$ as in the W853 capacity note. In particular $f$ is a permutation of the positive distances. For $0\le t\le1$, let $U_t=\operatorname{diag}(u_t)$ denote the unique positive symmetric scaling for which $S_t=U_t(D+t\Delta)U_t$ is doubly stochastic. Put $J=\mathbf1\mathbf1^{\mathsf T}/n$, $E_t=S_t-J$, and
\[
 \Psi_t=-\tfrac12\log\det(I-E_t^2).
\]
The estimates below have absolute implied constants, for $n\ge8$:
\[
 \|S_1-S_0\|_F=O(\sqrt L/n^{3/2}),\qquad
 |\Psi_1-\Psi_0|=O(L/n^3).
\]
Also $\|S_1-S_0\|_{\rm max}=O(\sqrt L/n^2)$. Subscripts max and F refer to the largest absolute entry and Frobenius norm. For a vector, the infinity norm means its largest absolute coordinate.

## Scaling estimates

At every $t$, one of the coefficients of $D,A$ in their convex combination is at least $1/2$. Thus in each row at most $n/4+1$ entries have weight below $n/16$. Each unscaled weight is at most $n$. For any row $i$ let $J_i$ be its set of columns with weight at least $n/16$. The mass of the doubly stochastic matrix inside $J_i\times J_i$ is at least $n-2|J_i^c|\ge n/4$. It is at most $n(\sum_{j\in J_i}u_j)^2$. The row normalization at $i$ gives $u_i\le32/n$. Conversely $1\le n u_i\sum_j u_j$ gives $u_i\ge1/(32n)$. In particular $\|S_t\|_{\rm max}\le1024/n$ and $\|S_t\|_F=O(1)$.

Any two row distributions have overlap at least $1/65536$: at least $n/4$ columns have both unscaled entries at least $n/16$. Thus $\operatorname{osc}(S_t x)\le(1-\alpha)\operatorname{osc}(x)$ for $\alpha=1/65536$, where oscillation is maximum minus minimum. Symmetry implies $\|E_t\|_{\rm op}\le1-\alpha$. Moreover if $(I+S_t)w=v$, then $\bar w=\bar v/2$ and $\operatorname{osc}(w)\le 2\|v\|_\infty/\alpha$. Hence $(I+S_t)^{-1}$ is uniformly bounded in vector infinity norm.

The row-normalization equations differentiated with respect to $\log u$ have Jacobian $I+S_t$. The implicit function theorem supplies smooth positive scalings on this interval; positivity and uniqueness at each point identify the local branches. Write $w=(\log u_t)'$ as a vector, let $W=\operatorname{diag}(w)$, and set $H=U_t\Delta U_t$. Differentiation gives
\[
 (I+S_t)w=-H\mathbf1,\qquad S_t'=W S_t+S_t W+H.
\]
Set $\eta=\sqrt L/n^{3/2}$. Each row of $\Delta$ has absolute sum at most $2\sum_d|\delta_d|\le2\sqrt{nL}$ and $\|\Delta\|_F\le\sqrt{2nL}$. Consequently $\|H\|_F$ and its largest absolute row sum are $O(\eta)$. We get $\|w\|_\infty=O(\eta)$ and $\|S_t'\|_F=O(\eta)$; the largest absolute row sum of $S_t'$ is also $O(\eta)$. Since $\|\Delta\|_{\rm max}\le\sqrt L$, the entrywise derivative bound is $O(\sqrt L/n^2)$. Integration yields the claimed endpoint estimates.

Since $H'=WH+HW$, the largest absolute row sum and Frobenius norm of $H'$ are $O(\eta^2)$. Differentiating the first displayed equation gives $(I+S_t) w'=-H'\mathbf1-S_t'w$, hence $\|w'\|_\infty=O(\eta^2)$. Differentiating the second gives $\|S_t''\|_F=O(\eta^2)$ by the preceding bounds.

## Cancellation in the derivative at the natural ordering

Define $G_t=E_t(I-E_t^2)^{-1}$. Its Frobenius norm is bounded uniformly, and $\|G_t'\|_F=O(\|S_t'\|_F)$ by the resolvent derivative rule and the uniform gap. Since $\Psi_t'=\operatorname{tr}(G_t S_t')$, it follows that $\Psi_t''=O(\eta^2)$. It remains to bound $\Psi'_0$.

In this paragraph all matrices are at $t=0$. Smoothness in the spatial index comes from the original distance weights. Consecutive coordinates of $Du$ differ by at most $\sum u_j=O(1)$; since $u_i=(Du)_i^{-1}$, their consecutive differences are $O(n^{-2})$. Thus adjacent columns or rows of $S$ differ entrywise by $O(n^{-2})$. The same is true of $G$: use $G=E+E[E(I-E^2)^{-1}]E$. An endpoint row of $E$ in this identity has Euclidean norm $O(n^{-1/2})$, and the difference between neighboring endpoint rows or columns has norm $O(n^{-3/2})$. In particular $G$ has entries $O(n^{-1})$.

Let $b_i=(SG)_{ii}$ and $a=(I+S)^{-1}b$. Then $b_i=O(1/n)$, its neighboring differences are $O(1/n^2)$, and $a_i=O(1/n)$. From $a=b-Sa$ and the neighboring row absolute-sum difference $O(1/n)$, the neighboring differences of $a$ are $O(1/n^2)$. The formulas for $w,S'$ and symmetry yield
\[
 \Psi_0'=\sum_{ij}u_i u_j\bigl(G_{ij}-a_i-a_j\bigr)\Delta_{ij}
       =\sum_{d=1}^{n-1}\delta_d q_d,
 \qquad q_d=2\sum_{i=1}^{n-d} u_i u_{i+d}
                     (G_{i,i+d}-a_i-a_{i+d}).
\]
Each summand defining $q_d$ is $O(1/n^3)$; for a fixed $i$, changing $d$ by one changes it by $O(1/n^4)$. The one lost endpoint term and the at most $n$ common terms imply $|q_{d+1}-q_d|=O(1/n^3)$.

Extend $q$ to a piecewise linear function of real distance and let $Q'=q$. As $f$ permutes the distances, $\sum_d[Q(f(d))-Q(d)]=0$. First-order Taylor expansion with the displayed Lipschitz bound gives $|\sum_d \delta_d q_d|=O(L/n^3)$. Taylor expansion in $t$ with the already established $\Psi_t''=O(\eta^2)$ proves $|\Psi_1-\Psi_0|=O(L/n^3)$.

For context, Divoux and Wang (2026), Proposition 3.1, prove a uniform determinant approximation to the normalized permanent assuming bounded entries on scale $1/n$ and a fixed operator-norm gap: https://arxiv.org/pdf/2610.23755v1 . Both hypotheses hold for $S_t$ here. The comparison of determinant factors above is a derivative estimate specific to these Toeplitz profiles.
