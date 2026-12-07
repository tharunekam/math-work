# Incoming-neighborhood exclusion of two degree-three, four degree-four and six degree-five rows

Consider an admissible twelve-point E127/H3 template with three disjoint holes. The outgoing-degree histogram [0,0,0,2,4,6] is impossible. Two exact finite interval checks prove this using the incoming neighborhoods of individual vertices.

The earlier three-hole packet gives maximum outgoing degree five and signed pair codegree at most six. Its tree is 8716f58e42b84f5b24dbe5f7b17433af47b0425e at commit 4bec87ce19ad3ab9a4a188b0db378e68911c4e8b. The minimum indegree four argument also appears in tree 13fcc749b9ae64da5cb0ec83b60fcdcec4759c53.

## Local data

A blank pair outside a common hole needs at least four common predecessors, since none of its ten triples is a hole and at most six are ordinary. A vertex of indegree at most three would therefore have every blank neighbor in its own hole, at most two neighbors. Its outgoing degree at most five leaves at least three blank pairs. Thus every vertex has indegree at least four.

Let T, Q and P respectively be the two degree-three vertices, four degree-four vertices and six degree-five vertices. The signature of v records its outgoing degree d_v, its isolated indicator e_v, and three integers (t_v,q_v,p_v), counting its incoming neighbors from T, Q and P.

Every signature satisfies
choose(d_v,2) + 2*t_v + 3*q_v + 4*p_v = 22 + 2*e_v.
Its three incoming counts sum to at least four and obey their class sizes, excluding v itself.

Across all signatures the respective totals of e,t,q,p are 3,6,16,30. The numbers of internal arcs of T, Q and P are at most 1,6 and 15. Sorting interchangeable signatures within each class leaves exactly 242 signature multisets.

The nine supported vertices can be partitioned into three unordered holes in 280 ways. There are 67760 labeled signature/partition combinations. Their isomorphism classes under permutations of equal signatures number 7468. Two partitions are equivalent exactly when the sorted list of their three sorted triples of signature colors agrees. The holes are pairwise disjoint, so independent matches within their three triples extend to a vertex relabeling.

## Two row identities

Write I_v for the incoming neighborhood of v. For distinct vertices v,w with no opposite arcs, the number of forks on their pair equals

F(v,w) = |I_v intersect I_w| + 1[w in I_v]*(d_w-1) + 1[v in I_w]*(d_v-1).

Write h(v,w)=1 if the pair is contained in one of the three holes, and zero otherwise. The signed-codegree deficit is

delta(v,w) = F(v,w) - (4 - 2*h(v,w)).

Indeed, the ten triples on the pair are split into ordinary triples, holes and forks. Thus delta equals six minus ordinary codegree plus h. All deficits are nonnegative and their sum at each vertex is four. Each individual deficit is therefore at most four.

For a fixed candidate I_v, the relation to every other candidate I_w determines two integers. They are the outgoing arc indicator 1[v in I_w] and delta(v,w). If all candidates belong to an actual template, the sums over w of these integers are respectively d_v and four.

## Safe elimination

Initially the candidates at v are all subsets of the other eleven vertices with exactly t_v, q_v and p_v members from the respective classes. Fix a candidate at v and one other vertex w. Reject a partner at w if it creates opposite arcs or if its pair deficit lies outside zero through four.

If some w has no eligible partner, discard the candidate at v. Otherwise, take the minimum and maximum attainable outgoing indicator over the partners at each w. Sum these minima and maxima. Discard the candidate whenever the resulting interval excludes d_v. Perform the same check for the deficit interval and target four.

These tests retain the incoming neighborhoods of every genuine realization. They can therefore be repeated after any earlier candidate removals, in any vertex order. An empty list at even one vertex excludes the whole case.

## Exact results

The first implementation starts with an additional necessary class-pair count. For each pair of vertex classes, the signature totals give the number of arcs crossing that class pair, or within it for equal classes. A pair which cannot meet its fork lower bound even with the largest possible common incoming neighborhood must be an arc. The number of such pairs cannot exceed the available arc count.

This bound leaves 3629 labeled combinations in 27 signature multisets, or 190 cases under equal-signature permutations. The increasing-vertex interval search eliminates 181 cases during its first sweep, eight during its second, and one during its third. No case survives.

The second implementation omits this class-pair bound entirely. It visits all 7468 marked cases, enumerates the incoming sets by separate bitmasks for T, Q and P, and processes vertices in the opposite order. It eliminates 7415 cases during the first sweep and the other 53 during the second. No complete directed template is enumerated by either search.

The complete 190-case input data and exhaustion records are in receipt.json. Independent per-case exhausted vertices and sweep numbers for all 7468 classes are in independent.json.

## Reproduction

Run `node verify.js` for the 190-case proof and `node replay.js` for the unrestricted 7468-case interval replay. Each command compares every recorded finite result against its frozen receipt.

Both computations were executed in the JavaScript V8 code-mode runtime. The separate native Node command and Lean formalization are pending. This proof is independent of the coordinate meet-in-the-middle census for the same histogram.
