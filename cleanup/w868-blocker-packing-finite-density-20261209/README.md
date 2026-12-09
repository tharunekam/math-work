# Review of blocker-robust multiway link packing: exact finite sampling

2026-12-09. Scoped mathematical support, not a review of the registered root statement, an upstream filing, or a Lean certificate.

Pinned W868 source: `2874856da57aeec957f2f895b01fe860027e972b`, `research/lefttosolve/Erdos595.erdos_595/w868/BlockerRobustMultiwayPacking.md`, blob `d1e64ec6c418adbf8a3075c240e023ef563e29c9`. Preserve the original author and the earlier all-centre extension at dc84f289c4c949311898187759fa171dbebb33e2. The finite-sampling refinement below is a separate support contribution.

## Review of the five mathematical steps

1. Additive slack and edge deletion. The forward direction uses the two-part condition to exclude any disconnection after at most s deletions. The reverse first repairs a hypothetical cut of size 1..k+s by deleting min(s,m-1) edges; the surviving crossing edge identifies a component in which the restricted two-part cut is nontrivial. Its size is at most k. Once all original two-part cuts exceed k+s, the graph stays connected after s deletions, so the analogous t-part argument works. Infinite crossing sets cannot become finite under finite deletions. For the finite s+1 packing conclusion the strict integer inequality becomes a weak k(t-1) inequality. No infinite packing criterion is required.

2. Quotient contraction. Counting multiplicity is essential. A violating set is proper by the global bound and has at least two vertices. Contracting it removes exactly its induced edges, so m' < k(t'-1), and the quotient remains connected even if the induced set itself was disconnected. This operation cannot collapse to a single part. The restriction argument is valid because the slack-sparse condition is imposed on all nonempty vertex subsets.

3. Peeling. A witness restricts to the component containing the protected edge after restriction and deletion of the blocker. The crossing endpoints survive in different parts. Empty parts are discarded and all retained crossing edges belonged to the original quotient. This proves downward persistence of removability; the same holds for finite nonempty books. For a stationary family, a weak partition produces a connected finite quotient, whose coarsening retains some crossing edge. The corresponding face is removable, contradiction. Set-sized stabilization follows from strict decreases removing distinct faces. The fixed point is the greatest stationary subfamily by monotonicity.

4. Randomized tagging. When an earliest retained edge is selected, every other retained edge was present at its deletion stage, including ties. Retention of this particular edge implies all retained vertices avoid its blocker, irrespective of the blockers of the other edges. Within its witnessing link component there are a>=2 occupied parts; outside it there is no incident edge crossing into the component in the stage link. Thus partition induction proves the stronger |E(R[U])| <= (k+s)(|U|-1) for each nonempty U. The probability lower bound only uses the fixed blockers of each individual tagged edge, not independence between different retained edges. The label-class conflict count charges each centre-tagged conflict to a centre and each book-tagged conflict to its tagged edge, which belongs to the tested set. Finite greedy colouring plus compactness therefore supplies a single countable splitter. The proof does not need to bound the ordinal length.

5. Finite simultaneous packing. Compactness of the six-valued tag choice product is valid: a violation of a finite induced density bound or the finite book-tag bound has a finite face witness. Any finite collection of such constraints is met by the peeling of the finite union of its witnesses, with arbitrary extension on other faces. A nonsplittable family therefore has a finite nonempty stationary subfamily for the chosen thresholds, not necessarily a finite nonsplittable family. Packing applies to the same family for every centre and every allowed vertex deletion. In the final least-cardinality argument read “a single nonsplittable colour graph” as “at least one”, not a uniqueness claim. Separating the palettes of the two induced sides and the bipartite crossing graph proves the stated residual nonsplittability. No root solve follows.

No mathematical gap found in these steps under the pinned hypotheses. The finite regressions below support but do not replace these arguments.

## Stronger finite density with the same hypotheses

Set K=k+s. Fix a finite vertex set W of n>=2 in the x-tagged link graph B_x, and let b=min(r,n-2). Every tagged edge has at most b blocker vertices in W, excluding both endpoints. Choose uniformly a subset of exactly l vertices of W, for 2<=l<=n-b. Retain an edge if its endpoints are chosen and its own blockers are not chosen. The pinned partition induction applies without change: every retained graph has at most K(l-1) edges.

For an edge with b_e blockers in W the retention probability is

    l(l-1)/(n(n-1)) * (n-l)_(b_e)/(n-2)_(b_e),

where (a)_j is the falling factorial. Each extra blocker multiplies the ratio by a number in [0,1], so this is at least the same expression with b_e replaced by b. Linearity of expectation, cancellation of l-1, and positivity of the denominator give the exact finite estimate

    |E(B_x[W])| <= floor(K n(n-1) (n-2)_b / [l (n-l)_b]).

The optimum over admissible integer sample sizes is attained at

    l* = max(2, ceil((n-b)/(b+1))).

Indeed for b>=1 and 2<=l<n-b, the ratio of f(l+1) to f(l), f(l)=l(n-l)_b, is (l+1)(n-l-b)/(l(n-l)). It is >=1 exactly when l<= (n-b)/(b+1). If equality holds the next integer is also optimal. For b=0 take l*=n, and f(l)=l. The stated l* is admissible in all cases. This proof optimizes the uniform fixed-size sampling bound, not the actual maximum tagged-graph density. Taking the minimum of the original bound, this finite bound and the trivial simple-graph bound is always safe.

A second refinement gives a uniform arboricity-style estimate. Use the original Bernoulli sampling with probability p=1/(r+1) for r>0 (p=1 for r=0). The induction implies |E(R)| <= K(|W'|-1_{W' nonempty}), so expectation yields

    p^2(1-p)^r |E(B_x[W])| <= K [np-1+(1-p)^n].

For r=0 the factor (1-p)^0 is 1. Since 1-(1-p)^n>=p for n>=1, the RHS is at most K p(n-1). Hence for all nonempty W,

    |E(B_x[W])| <= K A(r)(n-1),

with the same A(r) as the source. This replaces n by n-1, uniformly without an extra factor. In particular the finite arboricity criterion gives a decomposition into at most ceil(K A(r)) forests for every finite subgraph; compactness extends the decomposition to infinite B_x, since a monochromatic cycle has a finite witness. No infinite spanning-tree packing claim is being made. These sharper bounds also satisfy the original conflict-density estimates.

For r=0 the universal coefficient K cannot be decreased: take the cone at x over K_{K,N}, the complete bipartite graph. It is K4-free. Tag every triangle at x in the first round using the cut isolating its large-side endpoint in the link. That cut has K=k+s crossing edges and its two-block quotient is slack-sparse. The tagged graph has KN edges on K+N vertices, with KN/(K+N-1) tending to K. This proves sharpness of the universal no-vertex-blocker coefficient (not of the general r>0 factor).

## Exact regression

Run `node verify.mjs`. The exact JavaScript regression enumerates all connected loopless multigraphs on 2..4 labelled vertices with edge multiplicities 0..3, k=1,2 and s=0,1,2. For each weak partition it contracts violating subsets and checks the strict post-contraction invariant, connectedness, nontriviality and final induced-subset inequalities. This supplements the pinned simple-graph regression with multiplicity. It also enumerates every admissible fixed sample size for n=2..120, r=0..min(20,n), comparing the objective to the closed-form optimum using BigInt; it compares the new bound strictly to the original unrounded K A(r)n by cross multiplication.

Observed: 3,891 connected multigraphs, 23,346 threshold cases, 46,349 weak partitions, 1,734 contractions, 243,016 induced-subset checks; 2,328 sampling parameter cases, 126,319 objective comparisons, 2,328 strict finite-bound improvements over the original expression. No failed assertions. The regression does not independently re-enumerate the pinned edge-deletion equivalence counts or prove the infinite statements; those were reviewed mathematically.

## Boundary and integration

Return to the W868 owner for independent examination of the finite-sampling and arboricity refinements. No owner source edits, hosted workflow dispatch, upstream filing or registered root statement review. The result is written mathematics plus exact finite arithmetic, not a Lean kernel acceptance or an Erdős 595 solution.
