# Erdős sparse halves below one third and under small mean degree shortfall

**Theorem.** There is an absolute constant \(\kappa>0\) such that every triangle-free graph \(G\) on \(n\ge1\) vertices satisfying
\[
                D(G)=\frac1{n^2}\sum_{v\in V(G)}
                              (n/3-\deg_G(v))_+ \ \le\ \kappa
\]
contains \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. In particular the conjectured constant holds throughout a fixed interval \(\delta(G)\ge(1/3-\kappa)n\), and it holds for all sufficiently large graphs with \(\delta(G)\ge\lfloor n/3\rfloor\). Equality under the mean-shortfall hypothesis itself holds precisely for balanced complete five-cycle blow-ups with even part sizes. Indeed the [degree-free sharp local-density theorem](Mean-shortfall-local-density.md) proves the stronger sharp profile, unique equality and quantitative stability for every \( |q-1/2|\le1/12500\), possibly decreasing the same absolute constant. An [independent disturbed-matching proof](Mean-deficiency-equality.md) also gives the equality statement at one half. The first assertion permits vertices of degree zero and controls the integral of the *positive part* of the shortfall. The constant \(\kappa\) obtained below is existential.

There is also a uniform inverse statement. Write \(\beta\) for the minimum normalized unordered edge mass of a fractional half. For every \(0\le b<1/100000\) and \(\tau>0\) there is \(\eta(b,\tau)>0\) such that
\[
      D(G)\le\eta(b,\tau),\quad \beta(G)\ge1/50-b
      \quad\Longrightarrow\quad
      \text{at most }\tau n^2\text{ edge deletions make }G\to C_5 .
\]
If in addition \(\delta(G)/n\ge3/10+206b+\lambda\) for some fixed \(\lambda>0\), the original graph maps to \(C_5\) by taking the shortfall sufficiently small in terms of \(b,\lambda\). Every maximal triangle-free completion then is a proper complete blow-up of \(C_5\). A lower bound on every ordinary floor half implies the same lower bound on the fractional half minimum, so it also suffices in these inverse statements.

In particular, for every \(0\le b<1/100000\) there is \(\gamma(b)>0\) such that the sparse-half and exact inverse statements both hold under \(\delta(G)/n\ge 1/3-\gamma(b)\). In this pointwise range, equality in the discrete sparse-half theorem occurs exactly for the balanced complete \(C_5\) blow-ups whose five part sizes are even. Near equality the five class sizes and the total missing cross-edge mass obey the explicit estimates of [the closed-degree theorem](Closed-one-third.md) with the graph's own half deficit.

## Passing from mean shortfall to a genuine five-cycle partition

Represent \(G\) by its equal-interval step graphon \(W_G\). The argument also works for arbitrary positive finite vertex weights \(w_v\) summing to one; replace \(D\) by \(\sum w_v(1/3-d_v)_+\) with \(d_v=\sum_{u\sim v}w_u\), and count deleted edges by \(w_uw_v\). Let \(e_W(f)=\frac12\int Wff\) on densities \(0\le f\le1\) of mass \(1/2\), and put \(\beta(W)=\inf e_W(f)\). On a step graph this is exactly the physical weighted minimum, by averaging separately on each vertex interval.

We use three cut-limit facts on a common probability-space coupling. Total mass is one and \(\|K\|_\square=\sup_{A,B}|\int_{A\times B}K|\).

1. \(|\beta(U)-\beta(V)|\le\frac12\|U-V\|_\square\). Integrate the two indicator level sets of a density against the kernel, then take infima. Conditional expectation along the pullback shows that refinement leaves the infimum unchanged.
2. \(D(W)=\int(1/3-d_W)_+=\sup_A\int_A(1/3-d_W)\). Thus \(|D(U)-D(V)|\le\|U-V\|_\square\), by testing \(A\times S\). A limit with \(D=0\) has degree at least one third almost everywhere.
3. The space of graphons modulo cut equivalence is compact, and triangle density is continuous there. Therefore every sequence of triangle-free graphs with \(D\to0\) has a subsequence converging to a triangle-free graphon of degree at least \(1/3\) almost everywhere. [Graphon compactness and the counting lemma](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec13-16.pdf).

Suppose the deletion conclusion failed for some fixed \(b,\tau\). Take counterexamples \(G_k\) with \(D(G_k)\to0\). On a cut-convergent subsequence the limit \(W\) satisfies \(\beta(W)\ge1/50-b>1/50-1/100000\). The [measured closed-degree theorem](endpoint/Closed-degree-graphons.md) supplies measurable classes \(C_0,\dots,C_4\) on which \(W\) vanishes on all incompatible pairs. On a coupling realizing cut error \(o(1)\), the sum of the integrals of \(W_{G_k}\) on these finitely many forbidden rectangles is \(o(1)\). The classes may split a single vertex among several colours on this coupling.

To recover an ordinary partition, independently colour each original vertex \(v\) using the conditional colour frequencies of its own fibre. On each original edge \(uv\), the endpoints are distinct. Its probability of being forbidden is therefore exactly the forbidden fraction on the product of its two fibres on the coupling. The expected total forbidden unordered edge mass is \(o(1)\). Some honest colouring has at most that cost, and deleting its incompatible edges gives a homomorphism to \(C_5\), contrary to the assumed fixed distance \(\tau\). This proves the deletion statement for all \(n\), including real-weighted finite graphs.

## From few deletions to the exact sparse-half bound

Fix \(b=1/200000\) and \(\tau=1/25489800000\). Put \(\kappa_0=\eta(b,\tau)\). If the fractional half minimum is below \(1/50-b\), concave two-coordinate transfer already gives a sparse floor half: transfer between two fractional vertices while preserving their total mass until one is full or empty. The cost is affine for a nonedge and concave for an edge, so one endpoint never increases it. For unweighted vertices discard any final partial vertex.

In the other case the deletion theorem puts the original triangle-free graph in the [degree-free one-sided edit neighbourhood of the five-cycle](One-sided-edit-neighbourhood.md). That lemma gives a sparse floor half at the stated \(\tau\) for every graph. Its numerical radius comes from the five-class estimates and the sparse-half neighbourhood in Norin–Yepremyan, Theorems 4.4, 4.8 and 5.5. This second step gives the exact coefficient even when the limiting minimum is exactly \(1/50\). [Norin and Yepremyan, Sparse halves in dense triangle-free graphs](https://arxiv.org/abs/1311.5818).

The result also holds for a true fractional half for positive real vertex weights, reducing the absolute constant to \(\kappa=\kappa_0/2\) if needed. For rational weights blow up to equal vertices with a common even denominator so a discrete half is a true half. For real weights approximate within the open condition \(D<\kappa_0\) by positive rational weights. Half selectors have a convergent subsequence whose limit is a feasible true half with cost at most \(1/50\). A uniform pointwise shortfall of at most \(\kappa\) implies \(D\le\kappa\); a floor degree of at least \(\lfloor n/3\rfloor\) implies \(D\le2/(3n)\).

## Restoring the actual graph and obtaining equality

For the exact inverse take \(\tau>0\) small enough that \(b+\tau\le1/80000\) and \(206\tau<\lambda\). The five-cycle-mappable spanning graph \(F\) left by the deletion theorem has \(\beta(F)\ge\beta(G)-\tau\ge1/50-(b+\tau)\). Apply [the restoration lemma](Subthreshold-Andrasfai-recognition.md) to \(F\subseteq G\), with the given minimum degree. It gives \(G\to C_5\). Every maximal triangle-free completion separately meets the same assumptions because adding edges increases the half minimum and the minimum degree and decreases \(D\). All five classes of its map are nonempty since otherwise its bipartition would give an independent half. Every compatible pair is complete by maximality. Applying the ten-half calculation to \(G\) inside this arbitrary completion gives its own five-part estimates. For \(b=0\) these force a balanced complete five-cycle. The elementary floor computation in [the closed-degree equality proof](Five-cycle-stability.md) gives precisely the even part condition.

For an explicit choice of the *minimum-degree requirement* in the uniform corollary one may take \(\lambda=1/1000\) and then \(\gamma(b)\le1/100\), as \(1/3-1/100>3/10+206b+1/1000\). Take \(\gamma(b)\) no larger than the inverse shortfall constant and the sparse-half constant as well. No numerical lower bound on \(\gamma(b)\) follows from the compactness argument given here.

## An interval of local densities in the same pointwise regime

Choose \(b=1/200000\) and the pointwise constant just constructed. For every positive real-weighted finite triangle-free graph in this minimum-degree range and every \(|q-1/2|\le1/25000\),
\[
                  \beta_q(G)\le L(q)=\frac{5q-2}{25}.
\]
The unique weighted equality case is the balanced complete five-cycle up to splitting twins. Ordinary graphs have a subset of \(\lfloor qn\rfloor\) vertices at the stated normalized bound. The proof of [the local-density interval](Local-density-interval.md) only needs the inverse at half gap \(c\) and uses \(|q-1/2|\le8c\). Insert \(c=b\). When the half minimum is at most \(1/50-b\), scaling or extending a minimizing half gives the strict upper bound \(L(q)-b/26\); the displayed scalar inequalities there remain strict as \(b\) decreases. Otherwise use the ten five-cycle selectors, whose cost average is at most \(L(q)\), with equality only for the complete balanced cycle. In particular a local minimum at least \(L(q)-b/26\) already forces a five-cycle map.

These statements allow arbitrary chromatic number and impose no given host or six-vertex frame. The unrestricted conjecture for triangle-free graphs with no control of the degree shortfall remains outside their scope.

[Exact replay of cut and physical-colouring estimates](verify_below_one_third.mjs) · [Replay output](below-one-third-replay.json).
