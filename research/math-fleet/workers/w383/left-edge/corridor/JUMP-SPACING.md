# A finite test of the gap between two consecutive period doublings

For consecutive strict jumps of the joint eventual period of the single-seed left diagonals at positions $j<q$, let $d=q-j$ and let $p=2^e$ be the joint period just before $j$. Within $5\le d\le28$, the necessary test accepts exactly $(d,p)=(5,1)$ and $(21,2)$. The generic five-site spacing rules out smaller distances. The first three actual jumps at $3,8,29$ illustrate the two permitted pairs. For every later consecutive pair with $p\ge4$, the distance is at least 29. The finite exhaustive computation here is reproducible; it has a separate status from a Lean kernel certificate.

## The finite state constraint

Write the left-moving recurrence as $z_i(t+1)=z_{i-2}(t)\mathbin{\rm xor}(z_{i-1}(t)\lor z_i(t))$. Work after all transients through $q$ have finished. The jump at $j$ requires $z_{j-1}=0$, $z_{j+1}=1$, and $z_j(t+p)=\neg z_j(t)$. These follow from the reset, toggle and latch laws. Every column through $q-1$ has period $2p$. At the next jump $z_{q-1}=0$, so $z_{q-3}=z_{q-2}$ at every time. Moreover the number of black cells of the far driver $z_{q-2}$ in any $2p$ consecutive ticks is odd; otherwise $z_q$ returns unchanged after $2p$ ticks and there is no jump.

At a time $t$, keep the $d-1$ bits $u_0,\ldots,u_{d-2}=z_j(t),\ldots,z_{q-2}(t)$. A state has $u_1=1$ and $u_{d-3}=u_{d-2}$. For one step the output low bit may be chosen arbitrarily, an enlargement justified by the external left driver. Every other bit updates by the displayed recurrence with virtual $u_{-1}=0$. Discard disallowed next states. This graph includes every actual corridor trajectory.

Couple two phases of the same $2p$-periodic trajectory as $(u(t),u(t+p))$. The states belong to the same strongly connected component; their low bits differ. In one step both components must follow the state graph. Label that product edge by the xor of the **source** far bits, so the sum modulo two of $p$ labels counts the driver over both halves. After $p$ steps the pair has swapped. Thus a necessary condition is a product walk of length $p$ from some $(u,v)$ to $(v,u)$ whose labels sum to one.

## The complete exponent check

The relation carries the target and accumulated parity. Its Boolean square composes the targets and xors the two parities, producing the relation for double the path length. Starting at length one, the checker tests the swapped target with parity one for every $p=2^e$. It stops at an exact repeated relation, using sorted full relation rows as the comparison key, so all larger exponents are covered. A nontrivial four-step cycle of relations at distance 23 is included. The entire eventually repeating part is negative for every tested distance.

Run `node corridor.mjs 5 28` from this directory and compare stdout with `results.json`. The compact encoding removes precisely the forced one and the duplicated far bit. The preliminary pruning just removes states with no available predecessor or successor; the SCC stage then retains genuinely cyclic states. An independent program that explicitly forms the uncompressed graph and SCCs gave exactly the same exponent statuses for distances 5 through 21, including both positive cases. For distances 22 through 28, the supplied compact program is the current reproducible computation.

## Consequence for center runs

The initial edge has unit period and the first possible doubling index is three. The generic five-site argument puts the second at least at eight. At the second jump the incoming period is two, so the third is at least 29. Every jump after that is separated by at least 29. Thus $P_{29s}\le2^{s+2}$ for $s\ge1$.

In LOGARITHMIC-RUN-DEFICIT.md the settled-strip argument proves $L(a)\le a-K$ whenever $a\ge(4P_K+1)(K+8P_K+8)$. Put $K=29s$ and $M=2^s$. Since $2s\le M$ and $M\ge2$, we have $4P_K+1\le(33/2)M$ and $K+8P_K+8\le(101/2)M$. Hence
\[
        a\ge 2^{2s+10}\quad\Longrightarrow\quad L(a)\le a-29s.
\]
This finite-automaton-strengthened deduction gives $a-L(a)\ge\frac{29}{2}\log_2 a-O(1)$. The earlier $5s$ bound does not depend on the corridor enumeration. Neither estimate controls whether the registered density equals one half.
