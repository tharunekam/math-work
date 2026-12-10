# A square-free vertex-cover capacity bound and robust data-dependent guard fibers

Written mathematics with independent exact finite replay. The canonical unrestricted root remains open. This strengthens the preceding constant-fiber obstruction in priced_layer_incidence_budget.md to a positive edit-distance obstruction, using the square exclusion in the *common* data-layer graph.

## 1. Cover capacity on an arbitrary cube

Let C be any square-free subgraph of Q_m, m>=2, N=2^m. Let T be a vertex cover of C, t=|T|, q=t/N. Put
\[
 h_m(q)=q-\frac{mq^2-q}{4(m-1)},\qquad h(q)=q-q^2/4.
\]
Then
\[
 \frac{e(C)}{mN}\le h_m(q).                                      \tag{1}
\]
The elementary bound is e(C)/(mN)<=q. The improvement is strict if q>1/m.

Proof. Let B count unordered pairs of members of T at Hamming distance two. Each such pair has exactly two common host neighbours. With a(x)=|N_Q(x) intersect T|, double counting and Jensen give
\[
 2B=\sum_x\binom{a(x)}2\ge\frac{m^2t^2/N-mt}{2}.
\]
Indeed sum_x a(x)=mt. Each distance-two pair in T consists of opposite corners of exactly one square. Since C is square-free, at least one of the four edges of that square is absent from C, and it is incident to one member of the pair. Charge the pair to such a missing incidence at a member of T. A fixed incidence (u,i) at u in T can receive at most m-1 charges, one for each possible other axis. Consequently
\[
 B\le (m-1)\left(mt-\sum_{u\in T}d_C(u)\right).
\]
Since T covers C, sum_{u in T} d_C(u)>=e(C). Rearranging proves (1). All counts are geometric and unoriented except the missing incidences at T. This proof does not require T to lie in one parity class or C to be optimal. A stronger nonlinear variant is
\[
 \frac{m^2t^2/N-mt}{4}\le
 \sum_{u\in T}\left[\binom m2-\binom{d_C(u)}2\right],
\]
because each charged pair corresponds to an unordered pair of directions at u with at least one missing edge. For t>0, Jensen yields
\[
 \bar d(\bar d-1)\le m(m-1)-(m^2q-m)/2,
 \qquad \bar d=t^{-1}\sum_{u\in T}d_C(u).
\]
This latter inequality is written only; the replay below tests the incidence-charge version (1).

## 2. Exact robust fiber budget

Use the notation of priced_layer_incidence_budget.md: n=m+k with m data and k guard axes, N=2^m, K=2^(n-1), and L_d(lambda) is the maximum of p-lambda*v at dimension d. Write lambda'=lambda*(m-1)/(n-1), L=L_m(lambda'), d_y=L-(p_y-lambda'*v_y)>=0 for each data-layer deficit, a=mean_y d_y, s=sum_guard(p_i-1/2), and D=n(L_n(lambda)-P(H)). The exact competitor inequality is D>=ma-s+z, z>=0. Also D>=-s+z by keeping the original data layers and replacing just the guard rows by parity.

For a geometric guard-site edge e=y--y' let S_e be its retained physical guard vertices in Q_m, g_e=|S_e|/N, q_e=1-g_e. The two data graphs A=H_y,B=H_y' have a common graph C=A intersect B. The mixed-square constraint makes Q_m minus S_e a vertex cover of C. Inclusion-exclusion and (1) give
\[
 h_m(q_e)\ge\frac{p_y+p_{y'}-1}{2}
 \ge L-\frac12-\frac{d_y+d_{y'}}2.                     \tag{2}
\]
This argument uses lambda'>=0 and retains the actual layer deficit, not an assumption that either layer has exactly optimal edge count.

Fix 0<beta<=1/2 with h_m(beta)<=L-1/2, and put
\[
 c=h'_m(\beta)=1+\frac{1-2m\beta}{4(m-1)}>0.
\]
The quadratic h_m is concave, so h_m(q)<=h_m(beta)+c(q-beta) for every q. Combining this with (2) yields the exact finite tangent constraint
\[
 q_e\ge\beta-\frac{d_y+d_{y'}}{2c}.                       \tag{3}
\]
For any g in [0,1] and q=1-g satisfying (3), one has
\[
 (1-\beta)\min(g,q)\ge\beta g-\frac{d_y+d_{y'}}{2c}.    \tag{4}
\]
If g<=1/2, this follows from beta<=1/2 and nonnegative deficits; if g>=1/2 the left side minus beta*g equals q-beta. Thus (4) is a bound on actual physical edit distance to either constant-full or constant-empty guard fiber.

Let R be the minimum number of physical guard edge edits needed to make *every* fiber constant, divided by K. No square-free constraint is imposed on the comparison graph, so this is a lower bound even if the target constant-fiber graph must be square-free. It is exactly (2/2^k)sum_e min(g_e,q_e). Since (2/2^k)sum_e g_e=k/2+s, and sum_e(d_y+d_y')=k sum_y d_y, summing (4) gives
\[
 (1-\beta)R\ge \beta(k/2+s)-\frac{k a}{c}
 \ge \beta(k/2+s)-\frac{k(D+s-z)}{mc}.                   \tag{5}
\]
Equation (5) includes every guard partition and every arrangement of data-dependent fibers; no independence between fibers or common support choices is needed.

## 3. Cofinal implication and limitation

Suppose hypothetically the limiting priced optimum is 1/2+delta with delta>0. The elementary square count gives delta<=1/4. For any fixed 0<gamma<delta let beta=2-2 sqrt(1-gamma); it satisfies h(beta)=gamma and beta<1/2. Since h_m converges uniformly to h and L_m(lambda')>=L_n(lambda)>=1/2+delta, the hypothesis for (5) holds for every sufficiently large m. For a sequence of absolute near-optimal graphs D=o(1), with any k>=1, k=o(m), the competitor inequality and -D<=s<=k/2 give a=o(1) and k/2+s>=(1/2-o(1))k. Hence
\[
 \liminf R/k\ge\frac{\beta}{2(1-\beta)}.
\]
The normalizing kK is the total number of physical guard edges in the host. Letting gamma increase to delta gives the corresponding limiting coefficient with beta=2-2 sqrt(1-delta). This is strictly stronger than the coefficient delta/[2(1-delta)] obtained by the trivial common-edge capacity bound e(C)<=m|T|. In particular the constant-guard-fiber obstruction survives a fixed positive fraction of guard-edge edits even if guard fibers are balanced only in aggregate. A positive fraction of fibers must have occupancies bounded away from both zero and one: if the average of min(g,q) is at least r>0, the fraction with min(g,q)>=r/2 is at least r/(1-r) (using the maximum 1/2 for all others). All statements concern physical guard-edge edits, not edits as a fraction of the entire ambient edge set, which can be o(1) when k=o(m).

This necessary condition does not prove a profitable repair from nonzero vacancy, nor does it control guard fibers with substantial data dependence. In particular it neither establishes a fixed positive vacancy-price bound nor proves CofinalSparseWitnesses. It rules out approximate constant-fiber shielding at absolute near-optimality under the hypothetical positive priced surplus.

## Replay

The companion JS exhausts all 15 square-free Q2 and all 2,902 square-free Q3 graphs and all their vertex subsets. It samples 48 deterministic greedy graphs in each of Q4 and Q5, with 48 sampled subsets per graph. It additionally checks every partition with at least two data axes and one guard axis in those graphs, builds each common data graph from the actual physical edges, checks the vertex cover, exact distance-two count, incidence charge and (1), and checks (3)--(5) at three rational prices and rational beta satisfying the finite tangent hypothesis using L=3/4 as an upper bound on all layer scores. For this finite replay L is not asserted to be the priced maximum in every dimension. Integer products fit in exact JS safe-integer range on these dimensions. The nonlinear degree remainder after (1) is not included in the replay. Connector-side exact replay: 253,404 cover checks, 2,360,942 opposite pairs, 765,730 incidence checks, 10,386 partitions, 17,970 actual common graph covers, 108,540 tangent checks and 108,540 robust fiber checks, 63,036 aggregate bounds, 6,451 positive aggregate lower bounds. Pinned branch-triggered replay 48654338761 at 3f24989fc3ed8869e135c15dc695bf7386c7d2ca is pending at initial checkpoint. No kernel certificate for this new theorem.

## 4. Parity-sensitive nonlinear refinement (written only)

The cover-capacity proof also controls shore imbalance. Write $q_0,q_1$ for the fractions of each of the two cube parity classes lying in $T$, so $q=(q_0+q_1)/2$, and set $a_0=(q_0-q_1)/2$. Counting distance-two pairs within each shore separately, with Jensen applied to the opposite shore, gives
\[
 B_b\ge \frac N8(m^2q_b^2-mq_b),\qquad b=0,1.
\]
Apply the incidence charge within each shore. This proves the finite refinement
\[
 \frac{e(C)}{mN}\le q-\frac{m(q^2+a_0^2)-q}{4(m-1)}.
\]
Thus a parity-unbalanced omitted guard set has an additional quadratic common-edge capacity penalty. Keeping track of the number of pairs of directions having at least one missing edge, instead of charging each missing incidence up to $m-1$ times, gives the sharper separate bound on the average retained degree $d_b$ over $T$ in shore $b$:
\[
 d_b(d_b-1)\le m(m-1)-(m^2q_b-m)/2.
\]
For $q_b=0$, omit that shore's term. Define
\[
 U_m(x)=\frac{x}{2m}\left(1+\sqrt{1+4m(m-1)-2m^2x+2m}\right).
\]
The average degree bound and the cover property give
\[
 \frac{e(C)}{mN}\le\frac{U_m(q_0)+U_m(q_1)}2 .
\]
The normalization includes the fact that a shore has $N/2$ vertices. Uniformly for $0\le x\le1$, $U_m(x)$ converges to $u(x)=x\sqrt{1-x/2}$. Its derivative on $[0,1]$ is $(1-3x/4)/\sqrt{1-x/2}>0$, and its second derivative is $(3x-8)/(16(1-x/2)^{3/2})<0$. Hence $[u(q_0)+u(q_1)]/2\le u(q)$, strictly when $q_0\ne q_1$. The new limiting capacity $u(q)$ is strictly smaller than $q-q^2/4$ for $0<q\le1$.

One may repeat (2)--(5) asymptotically with the tangent of $u$ and the uniform $o(1)$ error in $U_m$. For fixed $\gamma<\delta$ take the unique $\beta\in(0,1/2)$ with $u(\beta)=\gamma$; existence follows from $u(1/2)>1/4$. For every guard fiber the inequalities imply
\[
 q_e\ge\beta-\frac{(d_y+d_{y'})/2+o_m(1)}{u'(\beta)} ,
\]
with a uniform error over fibers and partitions with the same $m$. Equations (4) and (5) then give the same normalized limiting radius $\beta/[2(1-\beta)]$ with this strictly larger value of $\beta$. Letting $\gamma\uparrow\delta$ yields a sharper positive coefficient for the robust guard edit obstruction. This nonlinear and parity-sensitive refinement is written mathematics only; it has not been included in the finite replay or a Lean check. It still does not exclude substantially data-dependent guard fibers.

Pinned replay 48654338761 completed successfully. Actual receipt, raw log, and independent archive/source audit are saved under receipts/48654338761-recovered-20261210.json, receipts/48654338761-job.log, and receipts/20261210-guard-fiber-cover-audit.json. The downloaded ZIP digest and CRC, source/expected/actual SHA-256 values, actual output bytes and logged receipt fields were checked independently. The separate failed-native artifact and all 63 embedded receipt members plus seven source pins were independently verified; the direct BlockerSupport repair is still awaiting its own verdict.
