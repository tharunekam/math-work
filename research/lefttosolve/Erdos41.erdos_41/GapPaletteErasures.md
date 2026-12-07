# Exact gap erasures and monochromatic Schur pairs in physical windows

Let A be an ordinary integer B₃ set, let D be its full set of positive differences, and choose any n distinct sites X in an interval of diameter H. Join two of the binom(n,2) positive X-gaps when their sum belongs to D. The sum test can use any sites of A. A proper palette assigns colours to retained gaps so that no two gaps of one colour are joined. Write t=2^k, n=qt+r with 0≤r<t, for an integer palette size k≥1.

The exact minimum number of X-gap labels that must be erased to permit a proper k-colouring is

    E(n,k) = t binom(q,2) + rq.

For any partial k-colouring of those labels, if s are uncoloured and M is the number of unordered same-colour pairs whose sum is in D, then

    nk M ≥ max(0,E(n,k)−s)².                                     (1)

Every pair counted in (1) has sum at most H, even though membership was tested in the unbounded D. The exact formula is independent of the spacings and unaffected by additional remote sites. In the uncoloured extremal terminology, the allowed retained arc count is the Turán number of the balanced complete t-partite graph. Shift graphs and their ordinary chromatic number are classical. Here the assertions concern quantitative erasure, stability, and additive collision counts measured against the actual integer row.

## Cut certificates and all extremizers

Positive differences have unique endpoints since B₃ implies Sidon. By the three-edge lemma in PositiveGapGeometry.lean, two positive gaps sum to an old gap if and only if their ascending arcs concatenate in either order. The sum is precisely the span of the resulting three sites. The graph on the gaps of X is therefore the shift graph on its ordered pairs. This identification holds with the full D for its edge test.

For each site v assign the subset S(v) of colours of incoming retained arcs. A proper colour c on u→v must belong to S(v) and be absent from S(u). Conversely any assignment of subsets of the k colours gives a proper colouring on every arc u→v for which S(v) is not a subset of S(u): choose any colour of S(v) outside S(u). Two concatenating arcs cannot have the same colour. Thus a prescribed erasure set permits k colours exactly when its remaining arcs admit such masks.

Every within-mask pair must be erased. The sum over masks of binom(m,2), where m is the class size, is minimized by class sizes q and q+1, giving E(n,k). This bound is attained: arrange all t masks in any linear extension of inclusion, assign consecutive batches of q or q+1 sites to them (exactly r larger), and retain every between-batch arc. This also covers t>n. More generally every optimizer admits balanced masks, erases precisely the within-mask arcs, and orders comparable nonempty classes so that each site of a proper subset class precedes every site of the superset class. Conversely all such assignments attain equality. Incomparable masks may interleave.

There is a deterministic stability budget. Suppose a proper retained palette has E(n,k)+u erasures, with class sizes m_S from its incoming masks. Exactly the sum of the following two nonnegative quantities is u:

* the excess of the within-class pair count over E(n,k);
* the number of erased between-class arcs.

Every pair ordered backwards across two comparable masks is charged to the second quantity. The first yields the precise variance bound

    Σ_S (m_S−n/t)² ≤ r(1−r/t)+2u.

## Repairing a palette with actual arithmetic collisions

For each physical site v and colour c, let i(v,c),o(v,c) count incoming and outgoing retained arcs. The number of violations is exactly M=Σ i(v,c)o(v,c): each chooses a unique ordered three-site increasing path, and every unordered conflicting label pair has exactly one such middle. Delete all incoming or all outgoing c-arcs at v, choosing the smaller side independently at every v,c. Their union has size at most Σ min(i,o), and removes every violation. By Cauchy–Schwarz its size is at most sqrt(nkM). The exact erasure minimum gives E(n,k)≤s+sqrt(nkM), proving (1). This counts actual equalities x+y=z with x,y the same colour; the colour or deletion status of z is unrestricted.

For an upper comparison on the full palette take consecutive balanced blocks indexed by 2^(k−1) masks on k−1 colours. Colour all between-block arcs by a cut colour and all within-block arcs by the last colour. Only three-site paths wholly inside one block are violations. For fixed k and growing n their number is asymptotic to n³/(6·4^(k−1)). This demonstrates the exponential scale of (1), to within a factor of order k. This construction concerns the palette of the chosen X-gaps.

## All gaps of bounded physical length

Let G_H have vertices D∩[1,H], with adjacency still tested by x+y∈D, even for sums above H. Write m for the largest number of A-sites in any closed interval of diameter H, for nonempty A⊆ℕ and H≥1, and b=ceil(log₂ m). Then

    b ≤ χ(G_H) ≤ b+2.

The lower bound uses the gap graph on the m sites of a maximising interval. For its matching finite bound, assign ordered sites their distinct b-bit rank words in numeric order, so each ascending arc has a bit switching from 0 to 1. For the global upper bound, number the whole row from zero and divide ranks into blocks of length 2^b. A gap of length ≤H spans at most m−1 ranks, hence crosses at most one block boundary. Colour internal arcs by their highest differing bit. Its value is 0 at the start and 1 at the end, so consecutive arcs cannot share that bit as colour. Colour crossing arcs by two separate colours according to parity of their boundary index. Two consecutive crossing arcs cross consecutive boundaries and receive different colours. The claim includes finite rows and the case m=1.

If the original zero-liminf assertion fails then A has a counting lower bound cH^(1/3) at every sufficiently large H, with some c>0. Any H-interval has O(H^(1/3)) sites by counting unordered triple sums in an interval of diameter 3H. Hence χ(G_H)=(log₂ H)/3+O_c(1). More quantitatively, on every such H, every fixed k-colouring that omits o(H^(2/3)) of the gaps of the initial row forces Ω_{c,k}(H) distinct same-colour summand pairs with old sum ≤H. In (1) one may also let k vary and keep its exact dependence. An upper bound contradicting this requirement for an arbitrary cubically bounded row remains open. The shift graph law itself is shared by every finite B₃ row.

## Verification

GapPaletteCuts.lean formalizes the full old-gap cut equivalence, the equal-word erasure obstruction and the 2^k bound. The numerical optimum, stability, supersaturation estimate and uniform short-gap upper bound above have written proofs. The standard-library checker check_gap_palette.py separately tests direct arithmetic membership inside the ten-site integer B₃ parent. It enumerates 64,169 partial colourings, 102,400 incoming-mask assignments, and the physical colouring at all radii 1 through 572 (39,515 adjacency tests). See receipts/gap-palette-checks.json. For background on classical shift graphs, see Pach, Tardos and Tóth, *Disjointness Graphs of Short Polygonal Chains* (SoCG 2022), https://doi.org/10.4230/LIPIcs.SoCG.2022.56 .
