# Moving-edge temporal separation for the single-seed orbit

Let $x_t(z)$ be the single-seed Rule 30 orbit and $z_j(t)=x_t(j-t)$. The adjacent pair $V_i(t)=(z_{i-2}(t),z_{i-1}(t))$ has permanent boundary values $V_0=00$ and $V_1=01$.

**Finite separation.** For every $0\le i<j$ and independently chosen times $r,s\ge0$, some $0\le k<j$ satisfies $V_i(r+k)\ne V_j(s+k)$.

For consecutive temporal pair values $p,q$, set $B(p,q)=(q_2\mathbin{\rm xor}(p_1\lor p_2),p_1)$. Left inversion gives $V_{m-1}(t)=B(V_m(t),V_m(t+1))$ for $m>0$, and $B(00,00)=00$. Equality on $j$ samples therefore implies equality of the predecessors on $j-1$ samples, with zero spatial indices kept at zero. After $j-1$ inverse steps it would identify the permanent $V_0$ and $V_1$. Their two values differ.

**Cyclic consequence.** Suppose the prefix through offset $h$ has a joint temporal period $P>0$ on a tail. Its $h+2$ pairs $V_0,\ldots,V_{h+1}$ occupy distinct rotation classes of $P$-letter words on four symbols. Equality up to a rotation would give matching windows of arbitrary length after choosing the starts on corresponding phases. The orbit-counting formula gives
\[
 h+2\le\frac1P\sum_{d\mid P}\varphi(d)\,4^{P/d}.
\]
For $P=2^m\ge2$, the right hand side is at most $4^P/P+(1-1/P)4^{P/2}$. This refines the labeled count $h+2\le4^P$ used in the W383 deficit proof. The backward temporal-pair method appears in Nersissian's [arXiv:2609.25077](https://arxiv.org/abs/2609.25077) and the sponsor's independently checked [R30-20261022-0616de](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261022-0616de).

The two Lean modules state finite separation for the abstract and actual orbit. The cyclic counting corollary is a written deduction. The single-seed center density remains open.
