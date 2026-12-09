# Review and polynomial finite blocker bound
2026-12-09. Scoped support for W868, input 54a941b5f3a998118effad3b7fe4cf9263091b48, RobustBipartiteLinkSupports.md. Original argument and attribution remain with W868 and its cited sources (including Erdős–Hajnal). This is a review of supporting mathematics, not a review of a registered root statement, not a Lean verdict, and not a solution of Erdős 595.

## Review of the pinned argument

1. Countable colouring: for finite positive k, closure under common neighbours of k distinct vertices preserves cardinal at most max(|A|,aleph0), since each such neighbourhood is countable. Omega iterations suffice because any finite k-tuple lies in one iteration. The initial empty set is closed; unions of increasing closed sets are closed. At stage alpha of the continuous chain, the cardinal bound max(|alpha|,aleph0) follows at successors by closure and at nonzero limits by summing at most |alpha| sets of that size. No regularity of lambda is assumed. A vertex in a successor block has fewer than k neighbours in the earlier closed set; the k-valued second coordinate can be assigned independently within its block because the inductive first coordinate handles all internal edges. The two-coordinate countable colouring is valid.
2. Common-centre localization: two disjoint edges admit at most four graph edges intersecting both. A family of at least four pairwise intersecting distinct two-sets has a common vertex: otherwise the first three are the sides of a triangle, and no fourth distinct two-set meets all three. Every right edge meeting at least four spokes has the same centre. Cross conflicts in the centre conflict graph therefore must be tagged at that centre, and the fixed common label m dominates its n(x). Finite exclusion also gives the required uncountable exclusion. Edge-tag conflicts have bounded outdegree within the label class and finite degeneracy plus compactness gives the asserted colouring. Combining coordinates deals also with triangles whose edges have different labels.
3. Rectangular blocker exclusion: for each column b the left directed conflict graph has outdegree at most q=r+s; the undirected graph has at most q times its vertex count edges in every induced subgraph. Greedy degeneracy gives 2q+1 colours, hence a t-set of mutually compatible rows in (2q+1)t rows. The pigeonhole count on the right is correct, both finite and aleph1. After selecting fixed rows the right conflict graph has outdegree at most tq (a blocker edge can affect at most one right vertex), hence 2tq+1 colours by finite compactness. The final rectangle avoids each protected edge's own blockers, including blockers of other rows in the same column. Its least deletion ordinal exists regardless of cardinality; ties are still present before deletion, yielding contradiction. No use of uncountable regularity is needed beyond the fact that a finite union of countable sets is countable.
4. Erosion and finite consequences: tags are assigned once. An edge responsible for a finite book removes the entire remaining book, so its total number of tags is finite (or at most its prescribed finite threshold). If there is no finite stationary witness, each finite set admits the bounded tag assignment; violations of a finite excluded K_{N,M} or of an edge quota use only finitely many faces. Compactness is therefore legitimate for finite targets and is not used for infinite targets. A countable union of split colour classes gives one countable global splitter by taking the ordered pair of original class and splitting colour. The infinite stationary conclusion follows separately by transfinite peeling and the colouring lemma.
5. Strictness: the incidence graph of the projective plane over the algebraic closure of F2 is K_{2,2}-free, has infinite degrees and finite subplanes with arbitrarily large average degree; the cited minor criterion therefore yields unbounded finite clique minors. Flag transitivity transports an edge of a finite minimal support to any specified edge. In the join with an infinite independent set, the other link type is infinite complete bipartite and has the same unblocked minor property. Every edge has an infinite book. The K_{2,2} test at the independent-set centre deletes all triangles. This checks the claimed unblocked strictness only.

No flaw found in these arguments. The finite threshold below improves the proof, without changing the infinite exclusion or any other hypotheses.

## New theorem: polynomial square and rectangular exclusion

Let q=r+s, t>=2, A=q*t*(t-1), and B=(2*t*q+1)*(t-1)+1. A reverse-tag graph for the finite K_{t,t} erosion excludes K_{N,M} whenever N>=t, M>=1, N>1 and

    M*(N-1-A) > (B-1)*(N-1).

In particular it excludes K_{n,n} with

    n=A+B=3*q*t*(t-1)+t.

This replaces the previous sufficient square size max((2q+1)t, (2tq+1)t binomial((2q+1)t,t)) by a quadratic function of t for fixed q. The finite square bound is sufficient, not claimed sharp except q=0, where the exclusion is exactly K_{t,t}.

Proof: suppose the reverse-tag graph contains a rectangle with N left vertices and M right vertices. For a fixed column b define the left directed conflict arcs exactly as in the pinned proof. There are at most Nq directed arcs, no loops. Select a uniformly random t-subset U of the N rows. Each fixed arc has both endpoints selected with probability t(t-1)/(N(N-1)). By linearity the expected number of induced directed arcs is at most A/(N-1). The indicator of any arc is bounded above by the number of arcs; consequently the probability that U is independent for column b is at least 1-A/(N-1). Summing over all M columns (no independence between columns needed), the expected number of good columns is at least M*(N-1-A)/(N-1). By the strict displayed inequality this exceeds B-1. Some U therefore has at least B good columns, since their count is integral.

For this U, take the right conflict graph on the good columns just as in the pinned proof. Its outdegree is at most tq and the underlying graph is (2tq+1)-colourable. Since B=(2tq+1)(t-1)+1, at least one colour contains t vertices. These columns together with U form the required blocker-free rectangle. Choosing its edge of earliest deletion contradicts its own deletion tag, exactly as in the pinned proof. The improved square follows on setting N=M=n=A+B: the difference between the two sides of the displayed inequality is n*(B-1)-(B-1)*(n-1)=B-1>0. For q=0 this is still strict (B=t>=2); no special probabilistic case is required.

This finite exclusion substitutes directly into the compactness proof in Section 4. It uses finite blockers, no new assumptions on G, S, the vertex-dependent budgets or the stationary family. It also works for a general rectangular selection with distinct protected target sides t_L,t_R: use A=q*t_L*(t_L-1) and B=(2*t_L*q+1)*(t_R-1)+1, with N>=t_L. The same argument proves the stated inequality sufficient to force a blocker-free K_{t_L,t_R}. Keep the original linear-left uncountable exclusion K_{(2q+1)t,aleph1}, which is stronger in that parameter.

## Exact arithmetic regression

The following JS was executed on 1023 pairs 2<=t<=32, 0<=q<=32; both the strict condition and comparison with the original square passed for every pair. This is a check of the thresholds, not a substitute for the argument.

```js
function choose(n,k) {
  let x=1n;
  for(let i=1n;i<=BigInt(k);i++) x=x*(BigInt(n)-i+1n)/i;
  return x;
}
let checked=0;
for(let t=2;t<=32;t++) for(let q=0;q<=32;q++) {
  let T=BigInt(t), Q=BigInt(q);
  let A=Q*T*(T-1n), B=(2n*T*Q+1n)*(T-1n)+1n, n=A+B;
  if(!(n*(n-1n-A)>(B-1n)*(n-1n))) throw Error("bound");
  let N=(2*q+1)*t, M=BigInt((2*t*q+1)*t)*choose(N,t);
  if(n>M) throw Error("comparison");
  checked++;
}
console.log(checked);
```

For q=1 the old sufficient square sizes at t=2,4,8,16 are respectively 150, 17820, 100024056, 1190560226405616. The new sizes are 8, 40, 176, 736.

## Handoff

Please examine the new polynomial refinement independently before integration. The review is scoped to the pinned W868 supporting file and does not assert Lean acceptance. No workflow dispatch, change to W868 producer branches, root submission or statement review was performed.
