# How many signed first rows have the same parity quotient?

Let $A(t)=\sum_{i=0}^m e_it^i$, $B(t)=\sum_{i=0}^m o_it^i$ have signed coefficients, with $e_0=o_0=1$. These are the even and odd signs of the normalized first row through degree $2m+1$. Write $Q=B/A$ modulo $t^{m+1}$ and let $N(Q,m)$ count all signed representations with the given constant terms. Reflection normalizes $o_0=1$.

**Sharp general bound.** If $Q$ is nonconstant and $k$ is the first index with $Q_k\ne0$, then $Q_k=\pm2$ and
$$
 N(Q,m)\le 2^{B(m,k)},\qquad
 B(m,k)=\#\{1\le i\le m: \lfloor i/k\rfloor\text{ is even}\}.
$$
Equality is attained at every $m\ge k$ by $Q=(1-ct^k)/(1+ct^k)$, for either sign $c$. For constant $Q=1$ the fiber has size $2^m$.

**Strict bound for the signed nine-row problem.** Suppose one representation arises in a full product that is integer-flat through degree $2m+1\ge53$. Then $k\le21$. With $\eta=(1-2^{-1/2})2^{-27}$,
$$
 N(Q,m)\le 2^{(m+k)/2}(1-\eta)^{\lfloor m/48\rfloor}.
$$
This counts every signed representation of the same quotient, including ones for which no completion has been specified.

## Branching at a single sign

The decision tree chooses $e_1,\dots,e_m$, keeping exactly prefixes with at least one completion realizing $Q$. All $o_i$ are determined by convolution. Set $s_j=o_j-e_j=\sum_{r=1}^jQ_re_{j-r}$, so $s_j\in\{-2,0,2\}$ and $s_k=Q_k=\pm2$. A branch with both signs at position $i$ requires $s_i=0$. If $i+k\le m$, the two possible values of $s_{i+k}$ share all terms except $Q_ke_i$. They differ by four and both lie in the permitted set. Consequently
$$
 (e_i,o_i)=(e_i,e_i),\qquad
 (e_{i+k},o_{i+k})=(ce_i,-ce_i),\qquad c=-Q_k/2.
$$
In particular no path branches at both $i$ and $i+k$. Position $k$ is forced even at the outset because $s_k\ne0$. Within each residue class of indices modulo $k$, at most every other position can branch. The chain starting at $k$ omits its first position. Their maximum total is $B(m,k)$, obtained by taking indices whose quotient on division by $k$ is even. A binary tree with at most $B$ proper branches along any path has at most $2^B$ leaves. In the displayed extremal quotient the equality $B(1+ct^k)=A(1-ct^k)$ makes each equal pair followed at distance $k$ by a forced opposite pair, and each opposite pair is followed by a freely chosen equal pair. This realizes the bound exactly.

## Excluding the extremal quotient jets

Write $F(x)=A(x^2)+xB(x^2)$ for the first row. A nonzero even multiplier cannot change any positive odd coefficient of $xF'/F$. If $Q=1$ through $t^{21}$, these odd ghosts through degree 43 agree with the ones for $1+x$. If $Q=(1-ct^k)/(1+ct^k)$ through $t^{26}$, the odd ghosts through degree 53 agree with those for the sparse polynomial
$$
 1+x+cx^{2k}(1-x).
$$
For a true target $C$, $xC'/C$ agrees with $xF'/F$ at every degree coprime to 210. The parity of its coefficients is fixed by the unsigned partition generating function with weights 1 through 9. Exact enumeration gives no allowable target through 43 for $1+x$, and none through 53 for any of the 42 polynomials above with $1\le k\le21$. The table lists the last matching degree for each sign. Thus a viable $Q$ departs from its corresponding extremal quotient by index 26. This is the only computed input to the strict bound.

## Uniform loss in a finite block

In the decision tree, each proper branch marks the position $k$ steps later on both children. An in-range marked position is forced by the displayed identities. Marks beyond the endpoint may be retained in the count. Write $f$ for the number of outstanding marks and weight a prefix after $d$ decisions by $2^{-(d+f)/2}$. Initially the weight is one. A proper branch sends half its weight to each child. A marked forced node sends its entire weight to its child. An unmarked forced node sends $2^{-1/2}$ times its weight to its child.

Fix $L=27+k$ consecutive decisions and any realized prefix at their start. If all unmarked nodes in this block branched, the locations of all branches inside the block would depend only on the incoming marks, independently of the subsequent signs. Among the first $k+1$ positions some position $j$ must branch, since $k$ consecutive incoming marks would then be followed by an unmarked position. Keep identical choices before $j$, use opposite choices there, then identical choices at every subsequent unmarked position on both paths. The two signed rows agree throughout this block except at $j$ and $j+k$: every marked position is the specified response to the sign $k$ steps earlier. Earlier prefixes were identical. There are at least 26 more decisions after $j$. Subtracting $B=QA$ on the two paths and canceling their first nonzero monomial gives $Q(1+ct^k)=1-ct^k$ through $t^{26}$. This contradicts the exclusion above.

Consequently each block has an unmarked forced node. Take the first such node on a path that reaches one. Each preceding proper branch divides weight by two; each preceding marked step preserves it. Along any path the number of proper branches in $L$ positions is bounded by $k\lfloor L/(2k)\rfloor+\min(k,L\bmod 2k)\le27$ for $1\le k\le21$. Thus at least a fraction $\eta$ of the block's initial weight is lost. Iteration bounds the total leaf weight by $(1-\eta)^{\lfloor m/L\rfloor}$. Each leaf has at most $k$ outstanding marks and hence weight at least $2^{-(m+k)/2}$. Finally $L\le48$ gives the stated inequality.

Run `python3 -I replay.py` to verify both independent exact sparse-template computations and the sharp unrestricted fiber sizes in all paired degrees one through eight.
