# An unbounded improvement in the single-seed constant-run bound

Write $L(a)$ for the length, including its first row, of the monochromatic center run beginning at time $a$ in the single-black-cell Rule 30 orbit. For each integer $K\ge0$,
$$a\ge 2^{2^{K+4}}\quad\Longrightarrow\quad L(a)\le a-K.$$
In particular $a-L(a)$ tends to positive infinity. Equivalently, for $a\ge65536$, the run loses at least $\lfloor\log_2\log_2 a\rfloor-4$ rows from the time-$a$ light-cone radius. The argument gives an additive estimate. It does not imply an asymptotic bound on $L(a)/a$ below one or equal black and white limiting frequencies.

David Condrey gives a sharp arbitrary-finite-row bound of $w+2$ in support radius $w$, with parity-specific constants. His Theorems 2 and 3 give the forced left halves: if a white center persists and the first black to its right starts at distance $d$, the bit at left depth $m$ is black exactly when $m=d$ or $m>d$ is odd. A black center forces the checkerboard with black at even left depths. For a run of finite length $L$, each formula is necessary for $0\le m<L$ at the run's initial row. This follows by left inversion on the finite light cone, or by Condrey's propagation-of-first-disagreement argument. The actual row at time $a$ always has a right-edge black at position $a$, so the white case for $a>0$ has a first right black. The pure Lean reconstruction in WhiteProfile.lean treats that finite white implication. Source: David Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30*, arXiv:2609.09431v1, Theorems 2, 3, 6, 7.

## Permanent diagonal markers

In the left-moving frame put $z_j(t)=x_t(j-t)$. Then
$$ z_j(t+1)=z_{j-2}(t)\mathbin{\mathrm{xor}}\big(z_{j-1}(t)\mathbin{\mathrm{or}}z_j(t)\big).$$
All $j<0$ are constantly zero and $z_0$ is constantly one. Each prefix $0,\ldots,j$ evolves as a deterministic finite state on $2^{j+1}$ possibilities. Denote its least eventual joint period by $P_j$.

Tigran Nersissian, *Diagonal Periods and Newton Supports of Rules 30, 86 and 135*, arXiv:2609.25077v1 (September 2026), gives the backward-map argument on periodic tails on the reflected side, the bound $\tfrac12\log_2(h+2)$, and the resulting infinitely many reset/integration doublings. Rule 86 is the spatial reflection of Rule 30, so that side is the left-moving frame used here. The following specializes the cited argument with the boundary phase fixed. Source: https://arxiv.org/abs/2609.25077

These periods cannot stay bounded. More quantitatively, suppose the prefix up to index $h$ is eventually $P$-periodic. Represent each column on the periodic tail by a cyclic binary $P$-word. For an adjacent pair $(b,c)$, its left predecessor is
$$H(b,c)=\big(Tc\mathbin{\mathrm{xor}}(b\mathbin{\mathrm{or}}c),b\big),\qquad (Tc)_t=c_{t+1\bmod P}.$$
The pair at sites $-1,0$ consists of the all-zero and all-one words and maps to the fixed all-zero pair. The chain of pairs from $(h-1,h)$ down to $(-1,0)$ and then the zero fixed point has $h+2$ distinct states. A repeated state before reaching the fixed point would place the nonzero pair $(-1,0)$ on a cycle. Consequently $h+2\le4^P$. This proves the periods are unbounded; finite prefixes of arbitrary width cannot all have periods dividing one fixed $P$.

If the prefix through $j-1$ has period $P$ after time $T$, adding column $j$ multiplies its least joint period by at most two and increases the needed transient by at most $P$. Indeed, if $z_{j-1}$ contains a one in its periodic block, that phase resets $z_j$ independently of its old value. Starting immediately after the reset the new prefix is $P$-periodic. If $z_{j-1}$ is constantly zero on that block, $z_j$ is toggled by the periodic input $z_{j-2}$. Its return after $P$ steps either fixes or complements its bit, hence it has period dividing $2P$ from time $T$. These are the reset and parity mechanisms proved by Eric Rowland, *Local Nested Structure in Rule 30*, §5, Proposition 2 and Lemma 3. Author's paper: https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf

Therefore every strict increase at $j$ doubles the previous period, requires an eventually all-zero $z_{j-1}$, and has recurrent black cells in $z_j$. Then $z_{j+1}(t+1)=z_j(t)\lor z_{j+1}(t)$ eventually, so $z_{j+1}$ latches permanently to one. Rowland also states this last consequence. There are infinitely many distinct eventual markers of the form $(z_J,z_{J+2})=(0,1)$.

## Bound on center runs

Choose two distinct marker starts $J_1,J_2\ge K$. For a sufficiently late time $a$, both have stabilized, and $a>J_i+2$. If $L(a)>a-K$, the necessary left profile applies at both depths $a-J_i$ and $a-J_i-2$, since those depths are nonnegative and at most $a-K$. The black-center checkerboard has equal color at those two depths. In the white-center case let $m=a-J_i-2$. In Condrey's profile, a black at $m$ and a white at $m+2$ force $m=d$. Indeed an odd $m>d$ would make $m+2$ black as well. Two distinct markers would demand two different values of $d$. This contradiction gives $L(a)\le a-K$.

For the explicit threshold take $M=2^{K+1}$ and $P=P_K$. The prefix transient and $P$ are each at most $M$. Let $j>K$ and $q>j$ be the next two strict increases; the old prefix periods are $P$ and $2P$. Applying the distinct-pair bound to the prefixes ending at $j-1$ and $q-1$ gives $j\le4^P$ and $q\le4^{2P}$. Both marker starts $j-1,q-1$ are at least $K$. Through $q+1$ every period is at most $4P$: $q$ doubles the old period and the next column latches to a constant. Allowing at most $4P$ extra times per column gives a stabilization time no larger than $M+4P(4^{2P}+3)$, already exceeding $q+2$. Since $P\le M$ and $M\ge2$, this is at most $2^{8M}=2^{2^{K+4}}$.

## Practical finite checks

Fixed blocks give substantially smaller thresholds. With $w$ left-edge bits packed least significant first, the exact update from the initial word 1 is
$z\mapsto ((z\ll2)\mathbin{\mathrm{xor}}((z\ll1)\mathbin{\mathrm{or}}z))\bmod 2^w$.
The included streaming verifier reproduces an identical word 16 updates after each indicated time, then checks two distinct adjacent black pairs in the indicated index interval in every one of the 16 phases. Overlapping adjacent pairs are allowed. Condrey's white profile has at most one adjacent black pair anywhere, and its black checkerboard has none. Thus these two pairs also forbid any long constant run.

| additively excluded length $K$ | width $w$ | threshold $a$ | late temporal period certified |
|---:|---:|---:|---:|
| 1,024 | 1,039 | 1,326 | 16 |
| 4,096 | 4,114 | 5,420 | 16 |
| 16,384 | 16,401 | 21,950 | 16 |

For every time from the indicated threshold onward, $L(a)\le a-K$. The proof of the all-$K$ theorem uses the deterministic prefix periods and the marker argument, independently of this finite table. The all-$K$ argument currently has a written proof; the center-run source files state the smaller kernel-audited milestones separately.

## Five-site spacing and a stronger explicit deficit

At a strict period increase at $j$, let $y=z_j$ on a late periodic tail. It takes both bit values since its inclusion strictly increases the joint period. The preceding and following columns $z_{j-1},z_{j+1}$ are permanently zero and one, respectively. The stencil then gives $z_{j+2}(t+1)=\neg y(t)$ and $z_{j+3}(t+1)=\neg(z_{j+2}(t)\lor z_{j+3}(t))$. In particular $z_{j+2}$ is nonconstant. If $z_{j+3}$ were eventually zero, the second equality would force $z_{j+2}$ to be permanently one, which is impossible. A new strict increase requires a permanently white predecessor. Positions $j+1,j+2,j+3,j+4$ all fail this requirement, so successive doubling positions differ by at least five. The first three columns have eventual constants $1,1,0$: $z_1$ latches to one on the first update, and $z_2$ then updates to zero. Thus the first strict increase has index at least three and there are at most $\lfloor(K+2)/5\rfloor$ increases through index $K$. In particular $P_{5s}\le 2^s$ for integers $s\ge1$.

Starting from the constantly black boundary $z_0$, each further column adds at most the preceding joint period to a sufficient transient. Therefore the transient through $K=5s$ is at most $5sM$ for $M=2^s$. For the next two markers, the bound in the preceding section now gives stabilization and inclusion by time $5sM+4M(4^{2M}+3)\le 2^{8M}$ (use $s\le M$, $M\ge2$, and $4M\le2^{2M}$). Consequently
$$a\ge 2^{2^{s+3}}\quad\Longrightarrow\quad L(a)\le a-5s,\qquad s\ge1.$$
Equivalently if $a\ge65536$, then $a-L(a)\ge 5\lfloor\log_2\log_2a\rfloor-15$. This additional factor comes from the exact local column-spacing argument. The logarithmic lower bound on diagonal periods itself is credited to Nersissian above.
