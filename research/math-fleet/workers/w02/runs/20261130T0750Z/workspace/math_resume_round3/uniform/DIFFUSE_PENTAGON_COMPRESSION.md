# Polynomially many cycles in a sublinear full-group compression

Let \(G\) be any minimum-order triangle-free \(k\)-chromatic graph and \(n=h(k)\). Use natural logarithms. For every sufficiently large \(k\), some family of

\[
 r=\left\lfloor \frac{1}{200}\sqrt{\frac{k}{\log k}}\,\log\log k\right\rfloor
\]

pairwise anticomplete induced five-cycles, all with original vertex degrees below \(16n/k\), has a full group compression of order

\[
 n+O\!\left(n/\sqrt{\log k}\right).
\]

The group contains independent dihedral actions on the cycles and **all** permutations of those cycles. The proof chooses the cycles to control the total number of distinct images of exterior neighborhoods. At any fixed proportional jump every graph of this order so obtained must have a \(k\)-coloring, with coherent colors on the representatives of all those images. This result alone does not rule out the existence of those colorings.

The bounded-load refinement below gives the full group on any \(r=o(\sqrt{k}/(\log k)^{1/3})\) cycles for \(o(n)\) excess, with at most three of the cycles touched by each host. If arbitrary independent dihedral motions suffice, a separate estimate below permits order \((k/\log k)\log\log k\) cycles.

## A probability distribution on available cycles

Let \(L\) be the subgraph induced by the vertices with degree less than \(16n/k\) in \(G\). Recall the previously established uniform bounds \(\chi(L)\ge k/2\), \(n=O(k^2\log k)\), and the elementary fact that a triangle- and five-cycle-free graph on at most \(n\) vertices has chromatic number at most \(6n^{1/3}=o(k)\). The elementary proof of the last bound appears in ECONOMICAL_FIVE_CYCLE_TWISTS.md.

At any stage with fewer than \(k/40\) cycles previously selected, let \(J\) be what remains of \(L\) after deleting the closed neighborhoods of those cycles. The deleted vertices are covered by at most five independent open neighborhoods per cycle, so \(\chi(J)\ge 3k/8\). Put

\[
 t=\lfloor k/8\rfloor,\qquad a=64\log(n)/k.
\]

Here \(0<a<1\) for large \(k\). For any probability distribution \(\mu\) on the vertices of \(G\), there is a five-cycle \(C\) of \(J\) such that

\[
 \mu(U_C)\le a,\qquad U_C=\bigcup_{d\in C}N_G(d).
\]

Indeed, sample \(t\) vertices independently from \(\mu\) and delete their open neighborhoods from \(J\). The remainder always has chromatic number at least \(3k/8-t\ge k/4\), and hence contains a five-cycle for sufficiently large \(k\). A particular cycle survives exactly if all the sampled vertices avoid \(U_C\), an event of probability \((1-\mu(U_C))^t\). If every cycle had \(\mu(U_C)>a\), the expected number of survivors would be at most \(n^5 e^{-at}<1\), since \(t\ge k/9\) eventually. This contradicts deterministic survival.

Apply finite minimax to the incidence matrix with host rows, available cycle columns, and entry \(1_{v\in U_C}\). The inequality just proved says \(\max_\mu\min_C\mu(U_C)\le a\). Therefore there is a probability distribution on the cycles of \(J\) with

\[
 \Pr(v\in U_C)\le a\quad\text{for every }v\in V(G).
\]

Independently of the distribution one also has \(|U_C|\le 80n/k\), from the five low original degrees. Both bounds hold conditionally on any history of fewer than \(k/40\) chosen cycles.

## Summing neighborhood orbits

Select \(r\) cycles sequentially using these conditional distributions. This makes the cycles pairwise disjoint and anticomplete. For a vertex \(v\), let \(T_v\) count the stages \(i\) at which \(v\in U_{C_i}\). For each fixed \(j\)-set of stages \(i_1<\cdots<i_j\), conditional expectation at the last stage, then backwards through the later stages, gives

\[
 \sum_v\Pr(v\in U_{C_{i_1}}\cap\cdots\cap U_{C_{i_j}})
 \le a^{j-1}\sum_v\Pr(v\in U_{C_{i_1}})
 \le a^{j-1}\,80n/k .
\]

The preceding events are measurable before each later sample, so no independence across stages is required. Summing over stage sets gives

\[
 \sum_v\mathbb E\binom{T_v}{j}\le\binom rj a^{j-1}\,80n/k
 \qquad (1\le j\le r).
\]

For an exterior host \(v\), \(T_v\) is exactly the number of cycles on which its neighborhood is nonempty. If it has a singleton on \(b\) cycles and an independent pair on \(c\) cycles, the exact number \(w_v\) of images of its neighborhood under the full group is

\[
 w_v=\frac{r!}{b!\,c!\,(r-b-c)!}\,5^{b+c}
       \le \binom r{T_v}10^{T_v}.
\]

Indeed the cycle positions of the two nonempty types can be chosen arbitrarily, and each occupied cycle then has five positions for its singleton or pair. All choices can be realized. The rest of the common core is fixed pointwise. For \(T_v=0\) the host contributes no excess. For every realized sequence, the total excess of the compressed graph \(H\) therefore satisfies

\[
 |H|-n=\sum_{v\notin D}(w_v-1)
 \le \sum_{j=1}^r \binom rj10^j\sum_{v\in V(G)}\binom{T_v}{j},
\]

where \(D\) is the selected cycle union. Extending the sum to cycle vertices can only increase it. On an exterior vertex with \(T_v\ge1\), the \(j=T_v\) term already dominates \(w_v-1\).

Taking expectations and using \(\binom rj\le r^j/j!\) gives

\[
 \frac{\mathbb E(|H|-n)}n
 \le \frac{80}{ka}\sum_{j=1}^r\binom rj^2(10a)^j
 \le \frac{80}{ka}\exp(2r\sqrt{10a}).
\]

For the last inequality the sum of \((r\sqrt{10a})^{2j}/(j!)^2\) is bounded by the square of the exponential series with nonnegative terms. Since \(\log k\le\log n\le3\log k\) eventually, the displayed choice of \(r\) gives \(2r\sqrt{10a}\le (2\sqrt{1920}/200)\log\log k <\tfrac12\log\log k\). Also \(ka=64\log n\). Hence the expected excess is \(O(n/\sqrt{\log k})\), and some realized family satisfies the theorem. The construction and all estimates hold at every sufficiently large index for each choice of minimum graph.

## More cycles with at most three contacts per host

Here a contact counts an occupied cycle, regardless of whether one or two vertices of that cycle neighbor the host. For any integer \(1\le r=o(\sqrt{k}/(\log k)^{1/3})\), there is a family of \(r\) cheap pairwise anticomplete five-cycles with \(T_v\le3\) for every host and a full-group compression of order \(n+o(n)\).

Modify the sampling process as follows. Before each sample, form the set \(W\) of vertices already counted at three stages. Stop if \(|W|\ge k/16\). Otherwise delete the open neighborhoods of **all** vertices in \(W\) from the graph of available low-degree vertices, in addition to the closed neighborhoods of the earlier cycles. There is still enough chromatic number for the same minimax argument: over at most \(k/40\) steps, after deleting those neighborhoods and also the \(t=\lfloor k/8\rfloor\) neighborhoods in the minimax proof, the residual chromatic number is at least \(k/2-5k/40-k/16-k/8=3k/16>6n^{1/3}\) eventually. Therefore every actual stage still has the same conditional marginal bound \(a\), and \(|U_C|\le80n/k\). For any stages after stopping put \(U=\varnothing\). The previous proof of the factorial-moment inequalities now applies to this padded process without change.

Once a vertex has reached three, the process either stops or avoids its entire open neighborhood in every later cycle. Thus \(T_v\le3\) for every history. A stop before selecting \(r\) cycles requires \(\sum_v\binom{T_v}{3}\ge k/16\). By Markov's inequality and the third factorial moment, its probability is at most

\[
 \frac{16}{k}\binom r3 a^2\,80n/k
     = O\!\left(r^3(\log k)^3/k^2\right)=o(1)
\]

even for \(r=O(\sqrt{k})\). Use the same pointwise upper bound on excess as before for a successful run. On a stopped run we need not construct a target. For **every** run define the nonnegative upper-bound variable

\[
 Y=\sum_{j=1}^{\min(3,r)}\binom rj10^j\sum_v\binom{T_v}{j}.
\]

The moment inequalities give

\[
 \mathbb E[Y]/n=O\!\left(
 \frac{r^2}{k}+
 \frac{r^4\log k}{k^2}+
 \frac{r^6(\log k)^2}{k^3}\right)=o(1).
\]

The conditional expectation of \(Y\) on successful runs is at most \(\mathbb E[Y]/\Pr(\mathrm{success})=o(n)\). At least one such run therefore has \(r\) cycles and actual excess \(o(n)\). This is a selection result; it makes no comparable load assertion for every possible family.

## Almost linearly many independently moving cycles

If the group acts dihedrally on each selected cycle independently and fixes each cycle as a set, a host touching \(T_v\) cycles has exactly \(5^{T_v}\) representatives. This imposes **all simultaneous choices** of the dihedral motions, not just separate single-cycle tests. For the initial unrestricted sampling process the binomial theorem and its factorial moment estimates give

\[
 \frac{\mathbb E(|H|-n)}n
 \le\frac{1}{n}\sum_{j=1}^r4^j\sum_v\mathbb E\binom{T_v}{j}
 \le\frac{80}{ka}\big((1+4a)^r-1\big).
\]

In particular, \(r=\lfloor k\log\log k/(2000\log k)\rfloor\) is eventually below \(k/40\) and gives expected excess \(O(n/\sqrt{\log k})\): use \(4ar\le(768/2000)\log\log k\) and \(ka\ge64\log k\). This proves deterministic existence for every sufficiently large index. Keeping the cycles in place is essential for this exact \(5^{T_v}\) orbit count.

## The order bound for an arbitrary cheap family

Without selecting the cycles adaptively one still has the sharper bound

\[
 |H|-n=O\!\left(\frac{n\,11^r}{kr}\right)
\]

for every family of \(r\ge1\) anticomplete low-degree five-cycles. To see this, write \(j=b+c\). The exact formula for \(w_v/11^r\) is the product of the probability of \(j\) in \(\operatorname{Bin}(r,10/11)\) and the probability of \(b\) in \(\operatorname{Bin}(j,1/2)\). For any fixed \(0<p<1\), the maximum atom of \(\operatorname{Bin}(s,p)\) is \(\Theta_p(s^{-1/2})\) for \(s\ge1\), by the ratio of consecutive atoms locating the mode and Stirling's formula there. If \(j\ge r/2\), it follows that \(w_v/j=O(11^r/r^2)\). If \(1\le j<r/2\), the bound \(w_v\le 2^r10^{r/2}\) gives the same estimate, since \(2\sqrt{10}<11\). The finite small \(r\) are absorbed by an absolute constant. Thus \(w_v-1\le O(11^r/r^2)T_v\) in all cases. Since \(\sum_vT_v\le80rn/k\), the order estimate follows.

Consequently, even every prescribed cheap family of \(r=\lfloor\log_{11}k\rfloor\) cycles costs only \(O(n/\log k)\) extra vertices. The bound is sublinear whenever \(11^r/(kr)\to0\), including ranges approaching \((\log k+\log\log k)/\log 11\) from an unbounded additive distance below.

## Why an individual host can have an exponentially large orbit

The largest possible value of the exact orbit formula, over \(b,c\), is \(\Theta(11^r/r)\). The upper estimate follows as above. For a matching lower estimate choose \(j\) to be a mode of \(\operatorname{Bin}(r,10/11)\) and \(b\) a mode of \(\operatorname{Bin}(j,1/2)\). Both modal atoms have order inverse square root of their respective number of trials.

Even vertex-criticality and the low degrees of the mobile vertices permit this worst individual profile. Start with a sufficiently high-index minimum graph \(F\) and \(r\) of its anticomplete cheap five-cycles. In the Mycielski graph \(M(F)\), keep each chosen cycle as originals or replace an independent subset of one or two of its vertices by their shadows. Each resulting five-cycle remains induced since an old-to-shadow edge has the same adjacency as the old host pair, and the replaced vertices were independent. Different cycles remain anticomplete. The apex sees precisely the replaced vertices on each cycle. Thus the numbers of singleton- and pair-contact cycles for the apex can be any prescribed \(b,c\) with \(b+c\le r\), including the maximizing choice. Original degrees have doubled, and shadow degrees are the corresponding old degree plus one. They remain \(O(|M(F)|/\chi(M(F)))\).

For completeness, \(M(F)\) is vertex-critical when \(F\) is vertex-critical of chromatic number \(q\). Deleting the apex leaves a \(q\)-coloring by host projection. If an original \(v\) is deleted, color the old \(F-v\) with \(q-1\) colors, give every shadow a fresh color, and give the apex an old color. If the shadow of \(v\) is deleted, give \(v\) alone a fresh \(q\)-th color, use any \((q-1)\)-coloring of \(F-v\) on the other originals and their shadows, and color the apex with that fresh color. The full graph has chromatic number \(q+1\) by Mycielski's theorem. This example concerns vertex-critical bases and particular cycle choices, without establishing the same extremal profile on an order-minimizing base.
