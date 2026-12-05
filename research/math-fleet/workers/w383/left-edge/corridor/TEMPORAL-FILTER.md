# Temporal predecessor filters and the 52-site lower bound

The two encodings in this directory give identical admissible power-of-two exponents at every distance from 5 to 28. The temporal encoding also exhausts distances 29 through 51. Its only positive cases over the full range are $(d,p)=(5,1)$ and $(21,2)$, where $p$ is the incoming period at the first strict jump. In particular the distance between consecutive jumps with incoming $p\ge4$ is at least 52.

## Reconstructing the corridor from one time word

Put the right boundary at $q-1$ and write $w_t=z_{q-2}(t)$ for its driver. Define $F_0(t)=0$, $F_1(t)=w_t$ and
\[
 F_{r+2}(t)=F_r(t+1)\mathbin{\rm xor}\big(F_{r+1}(t)\lor F_r(t)\big).
\]
Spatial inversion proves $F_r(t)=z_{q-1-r}(t)$ for every $r$ in the corridor. For $r\ge1$, $F_r$ depends on at most $\lceil r/2\rceil$ successive samples of $w$, by induction from the displayed formula. The truth table for $F_{r+2}$ therefore has only $2^{\lceil(r+2)/2\rceil}$ entries.

At distance $d=q-j$, the permanently black site $j+1$ and white site $j-1$ impose $F_{d-2}=1$ and $F_d=0$. The bit $F_{d-1}$ at $j$ must complement after $p$ steps. Form the ordinary sliding-window graph of $w$ of width $\lceil d/2\rceil$, retaining windows satisfying the two constraints. A transition discards the oldest bit and appends an arbitrary new one. Pair two phases in the same strongly connected component which have opposite values of $F_{d-1}$. The edge label is the xor of the two oldest raw bits of $w$, as its sum modulo two along $p$ steps is the total parity of the far driver over a $2p$ period. A strict next jump requires parity one and a swapped pair after $p$ transitions.

If a product-state path leads from $(u,v)$ to $(v,u)$, applying the coordinate swap to every transition gives a path back. Thus both states lie in the same product component. Pruning other states preserves all candidate closed walks. At distance 47 there are 52,564 paired states before this step and none in a swap-invariant component. At distance 51 the raw table considers $2^{26}$ windows, the core retains 164 states, and the 10,880 paired states have no swap-invariant component. For $d=23$ a swap-invariant component exists, but all powers of two fail with odd parity. The complete Boolean relation recurrence is recorded in results-temporal.json.

Run `node temporal-corridor.mjs 5 51` to reproduce results-temporal.json. The earlier spatial implementation, which does not use these temporal filters or swap-component pruning, separately checks distances through 28.

## An analytic restriction at every odd distance

Odd $F_{2r+1}(t)$ is permutive in its latest input $w_{t+r}$: $F_1=w_t$, and at index $2r+3$ the latest bit occurs only in $F_{2r+1}(t+1)$, by the support bound above. If $d=2m+1$ is odd, $F_{d-2}=F_{2m-1}=1$ consequently determines $w_{t+m-1}$ uniquely from its preceding $m-1$ bits. Its periodic trajectory is a deterministic feedback shift register on at most $2^{m-1}$ states. Since $z_j=F_{d-1}(w)$ negates after $p$ ticks and has period $2p$, it has least period exactly $2p$ (all divisors of $2p$ are powers of two). Hence $2p\le 2^{m-1}$, or **$d\ge2\log_2(p)+5$ at every odd distance**, independently of the scanned numerical range. This statement does not assume that successive jumps must have odd distance.

## Consequence for the logarithmic run estimate

The first strict jump is at index at least three, the second at least eight, and the third at least 29 by the table for incoming periods one and two. From the third onward the gaps are at least 52; consequently $P_{52s}\le 2^{s+2}=4M$ for $M=2^s$, $s\ge1$. The slightly more conservative clock budget $8P_K(K+8P_K+8)$ suffices for the adaptive strip argument. At $K=52s$, we have $2s\le M$, $8\le4M$, and this budget is at most $32M(26M+32M+4M)=1984M^2$. Thus
\[
   a\ge 2^{2s+11}\quad\Longrightarrow\quad L(a)\le a-52s,\qquad s\ge1.
\]
This gives $a-L(a)\ge26\log_2a-O(1)$ by the mathematical and computational argument. The finite automata have independent executable checks, separate from the Lean receipts for the geometric and clock ingredients.

The first actual doubling positions $3,8,29,400,87867$ already appear in [Stephen Wolfram's 2002 note](https://wolframscience.com/nks/notes-2-1--rule-30/). The reset and antiperiod mechanisms are also documented in [Rowland's paper](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) and in the sponsor's [R30-20261101-5da074](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-5da074). These numerical positions and mechanisms have pre-existing sources. The center density remains open.
