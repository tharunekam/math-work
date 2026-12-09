# Tree gluing for local binary edge primitives

Research note for `Erdos161.erdos_161.parts.i`. This is a structural lemma for the direction-affine feasibility program, not a resolution of the mixed triple endpoint.

## Theorem (connected-overlap tree gluing)

Let (X) be a finite set, (E\subseteq\binom X2), and let
\(g:E\to\mathbb F_2\). Let (X_1,\ldots,X_r\subseteq X) cover every endpoint of every edge in (E), and suppose every edge of (E) is contained in at least one (X_i). Form the intersection graph (T) on ([r]), joining (i,j) when (X_i\cap X_j\ne\varnothing). Assume:

1. (T) is a tree;
2. for every (ij\in E(T)), the graph induced by (E) on (X_i\cap X_j) is connected (a singleton overlap is allowed);
3. for each (i), there is (p_i:X_i\to\mathbb F_2) with
   \[
   g(\{x,y\})=p_i(x)+p_i(y)
   \]
   for every edge \(\{x,y\}\in E\) contained in (X_i).

Then there is a global (p:X\to\mathbb F_2) satisfying
\[
g(\{x,y\})=p(x)+p(y)\qquad(\{x,y\}\in E).
\]

### Proof

Root (T). We construct adjusted local potentials (q_i=p_i+c_i), with constants (c_i\in\mathbb F_2), proceeding away from the root. Suppose the parent (j) of (i) has already been adjusted. On the overlap (Y=X_i\cap X_j), for each edge (xy) of the induced overlap graph,
\[
(p_i(x)+p_j(x))+(p_i(y)+p_j(y))=g(xy)+g(xy)=0.
\]
Thus (p_i+p_j) is constant on every connected component of that graph. By connectedness it is constant on all of (Y). Choose (c_i) so that (q_i=q_j) on (Y). This choice does not disturb any previously aligned overlap. Indeed, if (i) had an already processed neighbor other than its parent, the intersection graph would contain a cycle. Hence the adjusted potentials agree on every overlap. Define (p(x)=q_i(x)) for any (i) containing (x); this is well-defined. Every edge is contained in some (X_i), where the desired identity follows from the local primitive. QED.

## Why this changes the 16-point analysis

The fifteen-point proof's one-point intersection case is the leaf case of this lemma: two local circuit-bearing pieces meet at one vertex, so their switches can always be aligned. At sixteen points, a plausible decomposition is into several affine 3-flats supporting all minimal odd circuits. If their intersection nerve is a tree and each overlap is connected in the constraint graph, local feasibility on each flat automatically gives global feasibility. This eliminates the need to compare independently chosen switches on every pair of flats.

The exact obstruction is now explicit: any counterexample assembled entirely from locally feasible circuit pieces must have either (i) a cycle in the intersection nerve, or (ii) a disconnected overlap constraint graph, or (iii) a minimal circuit not contained in any one piece. In the cyclic-nerve case, the residual obstruction is the sum of the switch mismatches around a cycle; it is a single \(\mathbb F_2\)-holonomy bit per independent cycle after choosing a spanning tree. This gives a finite-dimensional compatibility test rather than an uncontrolled family of pairwise switch comparisons.

## Verification boundary

The proof above is an elementary mathematical argument. No Lean source or kernel receipt is claimed for this note, and it does not prove that the required flat decomposition exists for arbitrary 16-point sets. The next substantive task is to show that the circuit-support hypergraph at size sixteen admits such a tree decomposition, or else classify the smallest cyclic-nerve obstruction and test whether its holonomy is forced to vanish by the six-point matching constraints.
