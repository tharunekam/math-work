# Signed clique reflection for Komjáth’s interlacing construction

Péter Komjáth constructs a graph on increasing tuples from the vertices and edges of a finite graph X. His Theorem 16 gives an induced vertex-Ramsey copy of X with matching clique number and, when X has an odd cycle, matching odd girth. The introduction treats bipartite X separately by prescribing a finite odd girth. The clique-number argument admits a global reversal of the vertex labels. This note proves the corrected statement for the paper’s power weights, gives a concrete example requiring that reversal, and identifies its role in the theorem. [Komjáth, Journal of Graph Theory (2020), definitions and Lemmas 9–14](https://doi.org/10.1002/jgt.22539)

## The statement

Let X be a nonempty finite graph on the integers from 0 to n−1. Choose an integer B≥4 and let \(w_i=B^{i+1}\). A forward edge of the tuple graph has offset wᵥ−wᵤ for some edge uv of X with u<v. Its relation Rᵈ(x,y) asserts x[d+k]<y[k] whenever d+k<t and y[k]<x[d+k+1] whenever d+k+1<t, on strictly increasing t-tuples. Take t≥2 maxᵢ wᵢ. This is sufficient index room for the clique argument.

Suppose x₀,…,xₘ form a clique, ordered by increasing minimum. Then there is an injection f from these vertices into X and one sign ε∈{−1,+1} such that every pair i<j has offset \(\varepsilon(w_{f(j)}-w_{f(i)})\). The base edge f(i)f(j) has the prescribed role. The injection statement for a one-vertex clique needs only the nonemptiness of X.

## A three-vertex example

Take X=K₃, B=4 and t=129, so the vertex weights are 4,16,64. For 0≤j<129 let the three entries at position j be 3j, 3(48+j)+1 and 3(60+j)+2, respectively. The first two tuples interlace at 48, the last two at 12, and the first and last at 60. In each case the entry at the shifted position lies below its partner, and the next entry, when present, lies above it. The first entry of the later tuple determines the offset uniquely.

The only labels satisfying all three equations are (2,1,0) with ε=−1. The monotone positive assignment would require its first difference to be 48 and its second to be 12, whereas the uniquely increasing labels give 12 and 48. Thus the signed forward-only statements printed in Lemmas 13–14 require the extra sign. The claim about clique number and the unordered edge roles survives.

## Proof

Write rᵢⱼ for the positive offset between rows i<j. For three rows x,y,z write a, b and c for the offsets of xy, yz and xz, respectively. The defining inequalities give x[a+b]<y[b]<z[0]<y[b+1]<x[a+b+2]. Also x[c]<z[0]<x[c+1]. Thus c is a+b or a+b+1. Every offset is at most max wᵢ−B, so a+b+2<t and c+1<t, including the shortest permitted length. Since B divides all offsets, c=a+b. The index bounds matter. For t=2 the three increasing tuples (0,1), (2,3), (4,5) interlace pairwise at offset 1, although 1 equals neither 1+1 nor 1+1+1. Thus the unrestricted wording of Lemma 9 needs a size hypothesis. The weights in the graph construction furnish it.

A difference of two distinct weights determines its ordered pair of indices. More generally, if three signed differences sum to zero, the positive endpoints and negative endpoints form the same multiset. To see this, collect the coefficients of the powers of B. Their absolute values are at most three. If a coefficient is nonzero, divide by the smallest power with a nonzero coefficient and reduce modulo B. This makes a nonzero integer of absolute value less than B divisible by B, a contradiction. This also proves the asserted uniqueness for a single difference.

Set s₀=0 and sⱼ=r₀ⱼ for j>0. The triangle equation shows that sⱼ−sᵢ=rᵢⱼ for i<j. If sⱼ=wᵤ−wᵥ, record its ordered pair (u,v) as the root eᵤ−eᵥ. A pairwise difference of the recorded roots is exactly the root of the edge between the corresponding rows, with the orientation chosen in that subtraction. Indeed the corresponding numerical relation is a sum of three signed differences, so the coordinate balance just proved applies.

Subtracting two distinct roots can give a root only when their positive endpoints coincide or their negative endpoints coincide. If two positive endpoints coincide, write the roots (p,u) and (p,v) with u≠v. Any third root whose positive endpoint differs from p would have to have both u and v as its negative endpoint. The case of a common negative endpoint follows by negating every root. Therefore all recorded roots share one positive endpoint or all share one negative endpoint. If there is just one recorded root, either description works.

Send the anchor row to that common endpoint, and each remaining row to its other endpoint. The rays give the adjacencies to the anchor. Each difference root gives the adjacency between the two other endpoints, including its edge role. These endpoints are all distinct because the recorded numerical positions are strictly increasing and every ray is a nonloop. A common negative endpoint gives ε=+1, and a common positive endpoint gives ε=−1. This proves the assertion for cliques of every finite size.

For the matching lower bound, use the disjoint tuples at positions (wᵢ+k,i), ordered lexicographically, for 0≤k<t. The second coordinate distinguishes different rows and resolves equality in the first coordinate. Row i interlaces with row j, i<j, exactly at wⱼ−wᵢ. Uniqueness of the ordered difference now makes this copy induced, with all edge labels preserved. Hence the tuple graph and X have equal clique number.

## Edge colours

Let A be any palette and let r≥2 be finite. If X has an A-edge-colouring avoiding monochromatic r-cliques, colour each tuple edge by the colour of its unique base role. A monochromatic r-clique would project injectively to a monochromatic r-clique in X by the common-sign theorem. In the other direction, the induced canonical copy restricts any such colouring of the tuple graph to X. Thus the tuple graph has exactly the same edge-arrow property for complete targets as X. For finite X it admits a finite edge-colouring avoiding monochromatic triangles, however large its vertex chromatic number is.

## Formal scope

KomjathClique.lean implements the actual interlacing inequalities, their three-row composition, the explicit reversal example and the common-side argument. KomjathOffsetArithmetic.lean connects the natural power weights to the previously pinned three-root balance theorem and takes the actual interlacing rows to a complete injective map in one of the two orientations. The original five interlacing and common-side declarations were checked with Lean 4.37.0-rc2 at 43f7d58a33e011af3f56e51cbc181da839f244e7. KomjathTupleGraph.lean defines the graph on genuine finite strict rows and derives the injection for an arbitrary indexing of a finite clique. KomjathInducedRow.lean defines the numerical rows giving the lower bound. The first two modules, together with the pinned CayleyRootBalance declarations, have a clean 12-declaration Lean 4.37.0-rc2 receipt at 8e7ee92c8f7084465ff6179fecf30f1815aca5b5. The graph and induced-copy modules are awaiting their own receipts. The separate vertex-colouring construction and odd-girth argument in Theorem 16 lie beyond this clique component.

A related proof with specially chosen congruence weights appears in [AnchoredInducedRamseyTraces.md](AnchoredInducedRamseyTraces.md). The exponent-four balance theorem has a [Lean 4.33.1 receipt](receipts/native-CayleyRootBalance-final.json).
