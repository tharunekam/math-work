# Exact integer physical marginals from odd cube signings

Let $q$ be a multiple of four. At each physical edge $e$ of $Q_n$ prescribe an even integer load $c_e\in[0,q]$, with signed mean $m_e=2c_e/q-1$. Write
$$
 Z_n=\{\,\mathbb E[\epsilon g(\epsilon)] : |g|\le1\,\},
 \qquad \epsilon\text{ uniform on }\{-1,1\}^n.
$$
For every fixed $0<\delta<1$ and $q\ge C_\delta n\log(2n)$ these loads are realized by $q$ graphs **odd on every square**, provided that at every odd vertex $y$ the incident vector $(m_{y,i})_{i=1}^n$ lies in $(1-\delta)Z_n$. The same choice of even-vertex signs for all $q$ graphs works for every such divisible load array. For arbitrary integer loads in the same interior, the parity of their sum on each square is the only obstruction to all $q$ children being odd. Every load array has a covered realization with at most $2n$ non-odd slots. Odd-vertex signs depend on the demanded loads. The realization is an exact equality of integer edge multiplicities.

The $n\log n$ scale is necessary for a universal load theorem of this kind, already inside a uniform physical box of radius $c_\delta/\sqrt n$. The lower bound on universal load arrays does not assert a matching lower bound for the orbit of any one specified input graph.

### A library of signs on a block of axes

Fix a signing $\sigma_{xy}$ of the cube with product $-1$ around each square, for example the signs from prefix parity. Every signing $\sigma_{xy}a_x b_y$ with even-vertex signs $a$ and odd-vertex signs $b$ is odd on every square when positive edges are retained. For a vector $\alpha\in\{-1,1\}^n$ let $\chi_\alpha(x)=\prod_i\alpha_i^{x_i}$. Its values at the even neighbors $y+e_i$ of an odd vertex $y$ are $\chi_\alpha(y)\alpha_i$.

A group of four graphs implements one signed column $v\in\{-1,0,1\}^n$ with any support $J$. Use two copies of the same pair of even gauges $\chi_\alpha,\chi_\beta$. On $J$ set $\alpha_i=v_i,\ \beta_i=-v_i$. Off $J$ put both equal to one. At $y$, the odd signs of one pair may be chosen as $s\chi_\alpha(y),-s\chi_\beta(y)$. This pair contributes $2s\,\sigma_{y,i}v_i$ in signed edge loads. The two signs $s$ of the two pairs together give $4t_y\sigma_{y,i}v_i$ for any $t_y\in\{-1,0,1\}$. The choice at each $y$ is independent of the choices at other odd vertices. The required signed load divided by four is an integer because $q$ is a multiple of four and $c_e$ is even.

On $d$ coordinates, for every $0<\eta<1$ and $M\ge C_\eta d$ there exist $M$ sign columns with matrix $A$ satisfying
$$
 (1-\eta)Z_d\ \subseteq\ M^{-1} A[-1,1]^M .
 \tag{1}
$$
Indeed the support function of $Z_d$ at $u$ is $h(u)=\mathbb E|\epsilon\cdot u|$. For $\|u\|_2=1$, the second and fourth moments give $1/\sqrt3\le h(u)\le1$. Take $M$ independent sign columns. The empirical support function $h_M(u)$ is the average of $M$ absolute dot products. Flipping one bit in column $j$ changes it by at most $2|u_i|/M$. Bounded differences imply $\Pr(|h_M(u)-h(u)|>s)\le2\exp(-Ms^2/2)$. On a sufficiently fine constant-radius sphere net of cardinality at most $(1+2/\kappa)^d$, every error is at most $s$ with positive probability for $M\ge C_{s,\kappa}d$. The empirical support function is a seminorm, so its maximum on the sphere is at most $(1+s)/(1-\kappa)$ and its variation between a point and its nearest net point is at most $\kappa(1+s)/(1-\kappa)$. The population variation is at most $\kappa$. Choosing $s,\kappa$ sufficiently small in terms of $\eta$ gives $h_M(u)\ge(1-\eta)h(u)$ everywhere, proving (1). In particular $C d$ columns can have their unnormalized zonotope contain the Euclidean ball of radius $3d$.

### Integer rounding and local corrections

For every integer vector $r\in A[-1,1]^M$, choose an extreme point of $\{\lambda\in[-1,1]^M:A\lambda=r\}$. At most $d$ coordinates are strictly between $-1$ and one; otherwise their columns have a linear dependence admitting a perturbation in both directions. Independently round these coordinates to signs with their prescribed means and keep the integral coordinates. The resulting integer residual $r-A t$ has expected squared Euclidean norm at most $d^2$, since each rounded column has squared norm $d$ and coefficient variance at most one. Some choice leaves norm at most $d$.

Split the $n$ axes into two nearly equal blocks, then split each nonsingleton block in the same fashion down to singletons. At every proper nonsingleton node $J$ preallocate $C|J|$ columns supported there whose zonotope contains the radius-$3|J|$ ball. At each singleton allocate three unit columns. The correction columns use $O(n\log(2n))$ groups of four graphs. Assign all remaining $M$ groups to the root. For $q\ge C_\delta n\log(2n)$, the root receives at least $(1-\delta/3)q/4$ groups and (1) applies with $\eta=\delta/3$. At an odd vertex multiply its demanded mean vector by the signs $\sigma_{y,i}$. This preserves $Z_n$ by coordinatewise sign symmetry. The integer vector $r=(q/4)(\sigma_{y,i}m_{y,i})_i$ therefore belongs to the root zonotope. This uses $(1-\delta/3)^2\ge1-\delta$.

Round the root to residual norm at most $n$. Each child's restricted residual has norm at most its parent's size, which is at most three times the child's size even for an odd split. Recursively apply the allocated columns and round. A singleton receives an integer of absolute value at most three, so its three unit trits finish exactly. This procedure is available separately at every odd vertex. The four-graph implementation yields only odd square faces throughout.

For a counting converse, $Z_n$ contains $B_2/\sqrt3$ by the support-function estimate. Thus every independent choice of edge load in the indicated parity lattice with $|2c_e/q-1|\le (1-\delta)/\sqrt{3n}$ qualifies. For $q\ge n$ this gives at least $(c_\delta q/\sqrt n)^{n2^{n-1}}$ demand arrays for large $n$. All odd signings number at most $2^{2^n}$: the quotient of two odd signings has product one around every square, hence equals a product of vertex signs (commute coordinate flips along cube paths). The number of ordered $q$-tuples is at most $2^{q2^n}$. For $n\le q\le c n\log n$ with sufficiently small fixed $c$ the arrays outnumber the tuples. This argument allows their even gauges to depend on the demands.


### The exact parity criterion and arbitrary physical loads

For an arbitrary integer $q$ and arbitrary integer counts $0\le c_e\le q$ under the same fixed star-interior hypothesis, the necessary and sufficient condition for all $q$ output graphs to be odd is
$$
 \sum_{e\in F} c_e\equiv q\pmod2
 \qquad\text{for every coordinate square }F .
 \tag{2}
$$
Necessity follows by adding the square counts of the $q$ graphs. To prove sufficiency, let $P$ be the edge-bit graph with entries $c_e\bmod2$. If $q$ is odd, (2) makes $P$ odd on squares; remove one such slot. If $q$ is even, choose any odd graph $G$ and remove $G$ and $G\mathbin{\mathsf{xor}}P$, both odd on squares. The residual counts are even. Remove two identical odd graphs if needed to leave a multiple of four slots. This uses at most four slots in total. Each residual star mean is $q/(q-O(1))$ times its old vector plus a perturbation of Euclidean norm $O(\sqrt n/q)$. A fixed smaller interior margin survives because $Z_n$ contains $B_2/\sqrt3$. In particular residual coordinate counts are in range. Apply the divisible version. For $n=1$ there are no square conditions and individual slots may be filled directly.

Without (2), every such integer array still has a physical realization by $q$ covered square-free children in which at most $2n$ children can fail to be odd. Take $s\in\{0,1,2,3\}$ with $q-2n-s$ divisible by four and first remove $s$ arbitrary odd graphs. Reserve two more slots for each axis $i$. On every direction other than $i$, the slots in that pair are a transverse parity row and its complement. Each of the two slots is covered and square-free regardless of its $i$-row. At an $i$-edge, other axis pairs contribute exactly $n-1$. Choose the two flexible bits to contribute zero or one so the required residual becomes even at that edge. The $2n$ slots jointly contribute either $n-1$ or $n$ there. The remaining mean vector equals $q/(q-2n-s)$ times its original value plus an error of norm at most $5\sqrt n/(q-2n-s)$. For sufficiently large $C_\delta$, the fixed interior margin survives, and the divisible construction fills all remaining slots by odd signings. This conclusion can be applied to the original independent isometry samples without duplicating them, if the number of non-odd children is allowed.

### Exchanges from actual copies of an input

Let $H$ be any graph on the cube edges, with edge density $p$, and suppose $|2p-1|\le(1-\delta)a_n$, where $a_n=\mathbb E|\sum_i\epsilon_i|/n$. Let $D$ have the retained degree distribution of its vertices and write $\sigma_D^2=\operatorname{Var}(D)$. Then
$$
 O_\delta(n^{3/2}+\sigma_D^2)
$$
isometric copies of $H$ can be exactly reassigned into graphs odd on every square. For inputs with $|D-np|\le K\sqrt n$ at every vertex, $O_{\delta,K}(n\log(2n))$ copies suffice. This applies to degree-regular inputs. It preserves physical multiplicity without prescribing individual output direction counts. In particular arbitrary half-density inputs admit $O(n^2)$ **odd** children, and inputs of variance $O(n)$ admit $O(n^{3/2})$.

Choose $q/2$ independent uniform isometries of $H$ and duplicate each copy, so all physical counts are even. At a fixed physical vertex, the signed presence vector $X$ from one isometry has mean $(2p-1)\mathbf1$. Conditional on source degree $d$, its positive entries are a uniform $d$-subset. For a Euclidean unit coefficient vector $u$, conditional variance of $u\cdot X$ is at most $n/(n-1)$ and its conditional mean is $(2d-n)\bar u$ with $|\bar u|\le 1/\sqrt n$. Thus the variance is at most $n/(n-1)+4\sigma_D^2/n$ and its centered absolute value at most $2\sqrt n$. Bernstein and a union over the $2^{n-1}$ odd stars and a fixed $1/2$-net of size at most $5^n$ give simultaneous Euclidean error at most $\delta/(4\sqrt3)$ in the empirical signed mean if $q\ge C_\delta(n^{3/2}+\sigma_D^2)$. The vector $a_n\mathbf1$ belongs to $Z_n$ using the fair majority table. Since $Z_n$ is centrally symmetric and contains $B_2/\sqrt3$, the resulting empirical star vectors lie in $(1-\delta/2)Z_n$. The preceding integer theorem applies.

For the bounded-degree-fluctuation claim one needs only a uniform constant near-zero exponential moment. Conditional on $d$, the centered projection is twice a sum of $d$ samples without replacement from $u_i-\bar u$. Its exponential moment is bounded by that of sampling with replacement: apply the arithmetic-mean bound for an elementary symmetric mean to the positive entries $\exp(2\lambda(u_i-\bar u))$. For $|\lambda|\le1/8$ each entry has uniformly bounded Taylor remainder, and the population variance of $u_i-\bar u$ is at most $1/n$. The conditional exponential moment is at most $\exp(C\lambda^2 d/n)$. The remaining centered mean $2(d-np)\bar u$ is bounded by $2K$ and has expected value zero, so its exponential moment is at most $\exp(2K^2\lambda^2)$. The resulting uniform tail bound for a fixed small constant error is $\exp(-c_{\delta,K}q)$ at each net point. The same star/net union then costs only $O_{\delta,K}(n)$ samples, leaving the $n\log(2n)$ term from integer realization.

The executable realizes integer star demands on actual four-cubes using the block correction rule, reconstructs every child signing, and checks each physical edge load and square. The universal theorems above are combinatorial arguments; they have not been formally verified in Lean.

## Sampling from the degree distribution on a single shore

Write \(p\) for the input density and keep the hypothesis \(|2p-1|\le(1-\delta)a_n\). One may choose either cube parity shore. Let \(D\) denote retained degree at a uniformly chosen vertex of that shore and \(v_D=\operatorname{Var}(D)\). Both shores have mean \(np\) by counting edges. The number of isometric copies sufficient for exact physical reassignment into odd-square children is at most
\[
 C_\delta\left(n\log(2n)+
 \frac{n^{3/2}}{\log(1+n^{3/2}/v_D)}\right).                 \tag{A}
\]
Omit the fraction when \(v_D=0\). In particular \(v_D=O(n)\) gives \(O_\delta(n^{3/2}/\log n)\). If the centered normalized degree on one shore has a uniformly bounded two-sided exponential moment at some fixed positive parameter, then \(O_\delta(n\log(2n))\) suffice, with the constant also depending on the moment bound. No per-child directional counts are imposed.

Choose the isometry law to send each tested odd star back to a uniform vertex of the selected source shore. The coordinate permutation is uniform independently of that vertex. Split the signed incident mean vector into its component along \(\mathbf1/\sqrt n\) and its orthogonal projection. In the scalar direction its centered sample is precisely \(Y=2(D-np)/\sqrt n\). Transverse to it one has a dimension-independent subgaussian bound, even conditional on the source vertex.

Here is the elementary projection estimate, in a form also covering fractional ensembles. Permute the coordinates of any fixed \(z\in[0,1]^n\) uniformly. For every real unit vector \(u\) and \(\lambda\ge0\),
\[
 \mathbb E\exp\{\lambda\langle u,z_\pi-\bar z\mathbf1\rangle\}
 \le \exp(\lambda^2/4).
\]
First take a zero-one vector with \(d\) ones, and put \(t=d/n\). For all \(a_i\ge0\), expand \(\prod_i(1+a_i X_i)\) for \(X_i=z_{\pi(i)}\). Each monomial on \(j\) distinct indices has expectation \((d)_j/(n)_j\le t^j\). Thus the product expectation is bounded by the independent Bernoulli product of the same means. The same statement holds for \(1-X_i\). Split the scalar sum into the terms with positive \(u_i\) using \(X_i\) and the terms with negative \(u_i\) using \(1-X_i\) and weights \(|u_i|\). Apply Cauchy–Schwarz to the two exponentials, compare each with independent centered Bernoulli variables using the product inequality, and use the bounded-variable exponential moment \(\mathbb Ee^{s(B-\mathbb EB)}\le e^{s^2/8}\). This proves the claim for a zero-one population. For a general vector integrate its binary threshold vectors over \(0\le t\le1\) and use Jensen on the exponential. Apply the bound to \(-u\) for the lower tail. Signed entries \(2z_i-1\) have the corresponding bound \(e^{\lambda^2}\).

For \(u\perp\mathbf1\), centering by the random conditional degree disappears identically. A \(1/2\)-net of the transverse unit sphere, of size at most \(5^n\), and at most \(2^{n-1}\) odd stars cost only \(k=O_\delta(n)\) independent samples for a simultaneous small constant Euclidean error. The scalar union needs no net. In general let \(B\) bound \(|Y|\) and \(\nu=\mathbb EY^2\). For fixed \(a>0\) the two-sided Bennett bound on the empirical scalar error of \(k\) samples is
\[
 2\exp\!\left[-\,\frac{ka}{2B}\log(1+aB/\nu)\right].
\]
Indeed the usual exponent is \(k\nu h(aB/\nu)/B^2\) with \(h(z)=(1+z)\log(1+z)-z\), and \(h(z)\ge(z/2)\log(1+z)\), as follows by differentiation. This also follows directly from \(\mathbb Ee^{sY}\le\exp[\nu(e^{sB}-1-sB)/B^2]\) and exponential Markov. Set \(B=2\sqrt n,\ \nu=4v_D/n\), and union bound on the stars. Choosing \(a\) a sufficiently small multiple of \(\delta\), combining both projection errors, and duplicating every sampled copy gives the interior and parity hypotheses of the integer theorem. Increase the even number of samples as necessary to meet the \(n\log(2n)\) integer threshold. This proves (A). A uniformly bounded exponential moment of \(|Y|\) gives \(\mathbb Ee^{sY}\le e^{Cs^2}\) for uniformly small \(|s|\) from \(EY=0\) and Taylor's theorem, so the scalar sample count in this case is \(O_\delta(n)\). [Bennett inequality, Theorem 5](https://www2.stat.duke.edu/~sschmid/Courses/Stat376/Papers/ConcentrationMeasureInequalities.pdf)

### Coordinated degree averaging

More generally suppose \(K\) fixed isometric copies have pointwise average degree \(\bar D(x)\) satisfying
\[
 |\bar D(x)-np|\le L\sqrt n
\]
on one chosen shore. Then \(O_{\delta,L}(n\log(2n)+Kn)\) original copies suffice, even with macroscopic degree fluctuations in the separate graphs. Use the entire \(K\)-copy ensemble as one fractional graph with edge values in \([0,1]\). Its star vector sums to \(\bar D(x)\). Draw independent global isometries of that ensemble, consistently mapping the tested odd vertices to the selected shore. The previous transverse bound for a permuted fractional vector applies unchanged. The centered scalar sample is bounded by \(2L\), at mean zero, giving the same \(O_{\delta,L}(n)\) sample bound. Duplicate each whole \(K\)-tuple and choose the number of tuples to make \(q\) a multiple of four above the integer threshold. When \(K\) is odd one can use an even number of tuples. For general \(K\) use the next even number, at additional cost at most \(4K\). Each physical count then has the required parity. This proves the assertion. The variance bound (A) also applies to the fractional ensemble with \(v_D\) replaced by the variance of \(\bar D\), with the probabilistic part multiplied by \(K\); the integer threshold remains \(O_\delta(n\log(2n))\).

This criterion includes a graph satisfying \(|D(x)+D(x+h)-2np|\le O(\sqrt n)\) on one shore for a single cube translation \(h\), by taking the two corresponding copies. More generally, on a parity shore viewed as a translate of the even translation group, averaging all \(K\) translations from a subgroup deletes all Walsh coefficients of the degree function on characters nontrivial on that subgroup. It suffices for the sum of the absolute surviving nonconstant coefficients to be \(O(\sqrt n)\). If the function has \(s\) nonzero nonconstant Walsh coefficients, choose \(h\) independent uniform even translations with \(2^h>s\). Each such character survives with probability \(2^{-h}\), so some generated subgroup kills them all and has at most \(2(s+1)\) elements. Consequently \(s=O(\log n)\) suffices for the \(O_\delta(n\log(2n))\) conclusion, with no restriction on the individual directional edge functions.

## How many edits or exceptional slots can replace odd signings?

Let \(N=2^n\), \(E=nN/2\). Keep the divisible, independently chosen interior box
\(|2c_e/q-1|\le(1-\delta)/\sqrt{3n}\) from the counting converse. For \(q\ge n\) and large \(n\) it contains at least \(L^E\) arrays, with \(L=c_\delta q/\sqrt n\). The following bounds concern all arrays in this box, as opposed to the isometric copies of one specified source.

Suppose outputs \(H_1,\ldots,H_q\) can realize *every* array and, on each realization, some odd graphs \(G_1,\ldots,G_q\) satisfy
\[
 \sum_{j=1}^q |H_j\mathbin{\triangle}G_j|\le bqN .
\]
No square condition on the edited outputs is needed for the lower bound. Relative to one of at most \(2^{qN}\) ordered odd ensembles, the summed integer load deviation is an \(E\)-dimensional integer vector of \(\ell_1\)-norm at most \(B=\lfloor bqN\rfloor\). The number of all such vectors is at most \(2^E\binom{E+B}{E}\le[2e(1+B/E)]^E\), by choosing signs and nonnegative absolute values with their slack. Consequently universality requires
\[
 c_\delta q/\sqrt n
 \ \le\ 2^{2q/n}\,2e(1+2bq/n).
\]
In particular, at \(q=\Theta(n)\) there exist divisible physical arrays for which realization requires \(\Omega_\delta(\sqrt n)\) edits per vertex per slot on average, or is impossible at that slot count; the constant can additionally depend on the bounding constant for \(q/n\). For each fixed \(\epsilon>0\), permitting as many as \(n^{1/2-\epsilon}\) edits per vertex per slot still gives a universal lower scale \(\Omega_{\delta,\epsilon}(n\log n)\). This follows by substitution for \(n\le q\le c_{\epsilon}n\log n\) with \(2c_\epsilon<\epsilon\) when logarithms are base two. Thus the \(n\log n\) threshold persists if every child of an odd ensemble is edited by an arbitrary matching of additions and a matching of deletions. Such edits have size at most \(N\) per slot. Any family of base templates of size \(2^{O(N)}\) obeys the same order bound, with the constant in the exponent adjusted.

There is also a sharp relaxation at a fixed linear slot count. Suppose at most \(k\) outputs may be arbitrary and the other outputs must be odd. The identities of the exceptional slots have no effect on the summed load, so they may be listed last. Each of the \(E\) edges then has just \(k+1\) possible contributions from the exceptional slots, yielding the necessary condition
\[
 k+1\ge c_\delta(q/\sqrt n)\,2^{-2(q-k)/n}.
\]
At \(q=\Theta(n)\) this gives \(k=\Omega_\delta(\sqrt n)\) as before, uniformly for \(q/n\) in a prescribed compact interval in \([1,\infty)\). Without any constraint on the exceptional graphs this is sharp. Take \(k\) of the same parity as \(q\), large enough that \(k\ge q(1-\delta)/\sqrt{3n}\); realize the first \(q-k\) slots by complementary pairs of the same odd signing. The remaining demand is an integer between zero and \(k\) at every edge. Assign each edge to exactly that many exceptional slots. This realizes all arrays with \(k=O_\delta(\sqrt n)\). The lower applies also to covered exceptional children; the matching upper here is specifically for unrestricted exceptional graphs.
