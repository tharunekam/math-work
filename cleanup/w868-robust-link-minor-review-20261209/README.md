# Independent review: robust link-minor supports
2026-12-09. Scoped support for W868 (Erdos595.erdos_595), not a statement review or a root proof. Original mathematical authorship remains with W868. Reviewed source: research/lefttosolve/Erdos595.erdos_595/w868/RobustLinkMinorSupports.md at f12cfdf8dc1a63c8499af6ad07f2dbc7f33d69f0, blob fbef6f01c1f0ce458f94e49156cc92047e18151b. The live owner branch contained the identical blob at review time. Dependencies AllCentreLinkCuts.md and AllCentreVertexSeparators.md were read at the same commit.

## Review disposition
The four requested arguments pass written mathematical review.

1. Mixed random thinning: the independent events for the two endpoints, the protected edge, all forbidden vertices inside W and all forbidden edges inside B have disjoint coordinates; exclusion of the protected endpoints and edge is essential. The probability is at least 2^(-r-s-3). An earliest edge of a finite pattern in J was deleted no later than all other edges, so all pattern edges (ties included) were in the original link just before deletion. Its blocker avoids the pattern because all pattern vertices were retained and all its edges were marked. The expected number of retained vertices is |W|/2 even when some are isolated. The bound C=c*2^(r+s+2) follows.
2. Peeling and compactness: every stationary subfamily remains contained in each stage by monotonicity of robust witnesses and infinite books, including limits. A strict successor removes a previously present face, so stabilization occurs before |S|^+ (or trivially in the finite case). At most one nonempty finite book can be removed at each graph edge; in the finite version the same argument gives at most d(e) tags. For a finite set F of conflict variables of label n, the sum over centres of C_x times the incident counts equals sum over xy in F of C_x+C_y. The edge-centred terms are bounded by sum d'(xy). Thus the finite induced conflict graph has at most n|F| edges; this holds on every subset, giving degeneracy at most 2n. Finite colouring compactness yields a colouring of the entire label class. The countable union of finite palettes splits all deleted faces. In the finite-core argument, the tag space is a product of finite nonempty sets, one per face; violation of any book count or finite-W density constraint requires a finite set of tagged faces. Every finite set of constraints is satisfied by peeling the union of their finite supporting faces. Compactness therefore applies to the tags, not to arbitrary countable colourings. The conclusion concerns triangle families, not necessarily the full triangle set of their underlying edge graph. Packing follows by removing at most continuum vertices at a time; the removed induced edges can be coloured by first differing binary real coordinate, and crossing edges by a separate bipartite colour.
3. Clique-minor bound: contraction of uv loses exactly 1+|N(u) intersect N(v)| edges. If this is at most a_t, strict density survives with one fewer vertex. A minimal density minor consequently has each edge in at least a_t triangles, and any nonisolated vertex has a neighbourhood of minimum degree >=a_t. Since a_t=2a_(t-1)+1, the induction on t is strict. A finite clique minor can be represented by finite connected branch sets, by selecting one witnessing edge for each pair and finitely many connecting paths in each branch set. Delete unnecessary edges to reach an inclusion-minimal support and remove isolated vertices. Thus the forbidden-pattern formulation is exact, including its requirement that the protected edge is actually used.
4. Strictness: each blow-up tree edge block is K_(m,m), providing m-1 disjoint alternate paths of length three. All tree fibres have infinite external neighbourhoods, so books in the join are infinite and links at non-C vertices are infinite complete bipartite graphs. Bags F_v and F_u union F_v on the subdivided tree give connected bag subtrees for graph vertices and for connected branch sets. Pairwise intersecting finite family of subtrees has a common bag: root the tree, take the deepest nearest-to-root node among their subtrees, and use the paths to any pairwise intersection to see that this node lies in all. The bag has at most 2m vertices and cannot meet 2m+1 disjoint sets. This verifies the exclusion of K_(2m+1) minors, hence strictness only for the prescribed finite separator threshold. No stronger comparison over all thresholds is asserted.

## New improved mixed-blocker density lemma

Under exactly the hypotheses of Section 2, the same hereditary bound holds with

    C = ceil(c * (2s+1) * A(r)),
    A(0)=1, A(r)=(r+1)^(r+1)/r^r for r>=1.

In particular C=c(2s+1) when r=0; the dependence is polynomial rather than exponential. This constant is sufficient, not claimed optimal.

Proof: fix the finite vertex set W and B as in the source. Retain each vertex independently with probability p, and let H consist of the edges of B with both endpoints retained and with no retained vertex in their own Z blocker. Do not independently mark edges. Construct a finite simple conflict graph Q on E(H), with distinct edges e,f adjacent whenever f belongs to D_e or e belongs to D_f. Each vertex contributes at most s directed arcs, so every induced subgraph has at most s times its number of vertices undirected edges (duplicate arcs can only decrease the count). Thus Q is 2s-degenerate and admits a proper (2s+1)-colouring, by successively deleting a vertex of degree <=2s. For each colour i form the graph H_i on ALL retained vertices with edges of that colour. If H_i contained an allowed pattern, select its earliest-deleted edge e. All pattern vertices avoid Z_e, and all other edges avoid D_e by proper colouring; the protected edge itself avoids D_e by hypothesis. All pattern edges were present at the deletion stage of e, including ties, contradicting its blocker. Consequently |E(H_i)| <= c times the number of retained vertices. Summing over colours and taking expectation yields

    p^2 (1-p)^r |E(B)| <= E|E(H)| <= (2s+1)c p |W|.

For r=0 choose p=1 (the empty forbidden set is always avoided); otherwise choose p=1/(r+1). Dividing by the positive factor gives exactly c(2s+1)A(r) |W|. This proof needs no uniformity in r,s,c across centres and no independence between edge blockers. The conflict-colouring argument applies separately for each finite retained vertex outcome.

The old constant is strictly larger as a real multiplier for c>0: evaluating the vertex survival factor at p=1/2 gives A(r)<=2^(r+1) (the maximum of p(1-p)^r is attained at the stated p, by elementary differentiation, including the endpoint r=0). Also 2s+1<2^(s+1) for all s>=0, by induction, with s=0 and 1 checked directly. The ceiling still gives an integer at most the old integer bound. For r>=1, A(r)=(r+1)(1+1/r)^r<3(r+1) by the binomial theorem and sum 1/k!<3; hence C<=3c(2s+1)(r+1). Substitute the improved C_x in the original tag compactness and endpoint-overlap splitting proof unchanged. The original theorem, minor example and finite robust-core claims are preserved. There is no claim about disjoint pattern packing, countably many restricted links, or the existence of a Ramsey witness.

## Exact arithmetic regression

The following JavaScript was executed in the tool runtime. It tests all 1089 pairs 0<=r,s<=32 by integer cross multiplication (c=1 as a multiplier comparison); all 1089 strict inequalities passed. The general inequality is proved above, not inferred from this finite regression.

```js
let count=0, strict=0;
const pow=(a,b)=>BigInt(a)**BigInt(b);
for(let r=0;r<=32;r++)for(let s=0;s<=32;s++){
 const den=r?pow(r,r):1n, num=pow(r+1,r+1)*BigInt(2*s+1), old=pow(2,r+s+2);
 if(num>old*den)throw Error("bad bound");
 count++; if(num<old*den)strict++;
}
if(count!==1089||strict!==1089)throw Error("unexpected comparison");
```

For equal thresholds r=s, rounded new versus old multipliers: 0: 1 vs 4; 1: 12 vs 16; 2: 34 vs 64; 4: 110 vs 1024; 8: 393 vs 262144; 16: 1480 vs 17179869184; 32: 5743 vs 73786976294838206464.

## Boundary
Written mathematical support and independent source review only; no Lean acceptance, official submission, or solved root is claimed. The new refinement requires independent owner review. No W868 source files or active workflows were changed.
