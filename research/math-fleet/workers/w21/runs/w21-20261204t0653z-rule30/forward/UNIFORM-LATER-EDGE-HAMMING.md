# A fixed later-edge band distinguishes each late row from every earlier row

Let $x_t(i)$ be the canonical singleton at age $t$ and physical site $i$.
For every starting depth $b$ and count $M$, there exist $R≥b$ and $T$
such that for every $u≥T$ and every $t<u$,

$$
\#\{k\in[b,R]:x_t(k-u)\ne x_u(k-u)\}\ \ge M .
$$

The interval uses depths from the left edge of the **later** row.
One can take $T>R$, putting all compared sites strictly west of zero.

**One hit for a fixed lag.** Fix $p>0$ and an earlier-row depth $s$.
Put $N=2^{2p}$ and $Q=\operatorname{lcm}(1,\ldots,N)$. The sponsor
theorem *BackwardBarrier.no_periodic_strip* with left endpoint $s+N$
and spatial period $Q$ gives $E≥s+N$ and a cutoff $V$. At every
age $a≥V$, the actual earlier edge row disagrees with every
$Q$-periodic field somewhere on $[s+N,E]$.

Suppose rows $a,a+p$ agreed at every physical site $j-a$ with
$s≤j≤s+N+E$. The sponsor theorem *EdgePeriod.local_return_model*
then gives a field of some spatial period $1≤q≤N$ agreeing with the
actual edge row on $[s+N,E]$. Because $q$ divides $Q$, the field
also has period $Q$. This contradicts the strip conclusion. Hence
every sufficiently late $a$ has a lag-$p$ mismatch in the finite
earlier-edge interval $[s,s+N+E]$.

**Several hits and all lags.** For $M=0$ the conclusion is immediate.
For $M>0$, select $M$ distinct eventually black depths $k_i≥b$.
Write $B=\max_i k_i$ and let $U$ be a common onset of their black
tails. For each positive $p≤B$, apply the one-hit statement $M$ times.
Start at $s=b$ and start each subsequent interval one beyond the
previous right endpoint. Taking the maximum of their cutoffs gives
$V_p$ such that there are at least $M$ distinct lag-$p$ hits in an
earlier-edge band $[b,R_p]$ at every $a≥V_p$.

Choose $R$ at least $B$ and every $p+R_p$ for $1≤p≤B$. Choose $T$
at least $U$, $R+1$, and every $p+V_p$ in this same finite range.
Given $u≥T$ and $t<u$, set $p=u-t$. If $p≤B$, then $t≥V_p$.
Each earlier-edge hit at depth $j$ becomes a later-edge hit at
$k=j+p$, since $j-t=k-u$. If $p>B$, at the selected depths $k_i$
the later row is black and the earlier row is white because
$k_i-u<-t$. Both cases give the required $M$ distinct hits.

**Prior results and scope.** The two main input theorems are in
WolframInstitute/Rule30PrizeKit, commit
9cf48d591785a51168f591c763de379ae7bb22b6, file
lean/Ruliology/CellularAutomata/Rule30HorizontalVocabulary.lean,
Git blob b72ee86093018476cbdf3ba3ddc19368a849e991.
Unbounded eventually black depths are supplied by
*Rule30LeftUnbounded.D_infinitely_many_black* at the same commit,
file lean/Ruliology/CellularAutomata/Rule30LeftUnbounded.lean,
Git blob 849820ee2124fde68afa9fab1e40906ba64dbec3.
The sponsor's *clean_initial_segment* also distinguishes earlier
ages using a width $u-b$ snapshot, which bounds the later depths by
$u$. The fixed upper depth $R$ above uses *local_return_model*.
The sign of a small-lag change is unrestricted. The observation sites
move west with $u$, so the statement leaves the center unresolved.
