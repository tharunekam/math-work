# Exact single-flip compatibility and one-sided clique packing

2026-12-04. Written proof following NearRowPacking.md. This moves beyond a sufficient disjoint-witness test: at edit radius one it gives a necessary AND sufficient condition for a pair of feasible edited rows to coexist in a specified color. It also gives an exact integer packing criterion for whole one-sided groups.

## 1. Restricted transversal characterization

Let G be any retained (k,k)-avoider and P an individually feasible red-neighbor pattern, Q=V(G)\P its blue-neighbor set. Let H_R be the hypergraph of all red (k-2)-cliques within P; H_B the hypergraph of all blue (k-2)-cliques within Q. Let F_R be the subset of P on which a single red-to-blue flip preserves individual feasibility, and F_B the subset of Q on which a single blue-to-red flip preserves feasibility. In particular,

    u in F_R iff u in P and Q intersect N_B(u)
                   contains no blue (k-2)-clique.        (32)

Proof: removing u from the red row cannot create a red (k-1)-clique; any newly created blue (k-1)-clique must consist of u and a blue (k-2)-clique in its common blue neighborhood within Q. The blue-swapped condition is identical.

Let tau_R^* be the minimum cardinality of a hitting set for H_R contained in F_R (infinity if none); define tau_B^* symmetrically. Then

    Two individually feasible rows within Hamming distance one of P
    can be joined by a RED edge preserving (k,k)-avoidance
                      iff tau_R^* <= 2.                 (33)

Here the two row patterns may be identical, but the two new vertices are distinct. The blue analogue uses tau_B^*.

Proof necessity: take any such pair of patterns A,B. Their common red neighbors A intersect B must be red-(k-2)-clique-free, since otherwise the two new vertices and that clique make K_k. Each row can remove at most one element of P, and that element must be in F_R by individual feasibility (a one-edit row cannot simultaneously remove and add). Thus D=P\(A intersect B) is a subset of F_R of size <=2 meeting every member of H_R. Proof sufficiency: given D, choose two feasible red-neighbor rows P with one deletion each to realize D as their union of removed labels; when |D|=0 use P twice, and when |D|=1 use P and P with that deletion. Their common red neighbors are exactly P\D. The new red edge cannot create a red K_k and no blue K_k can contain both new vertices. Each row is individually feasible, so every possible new K_k is excluded. This proves (33).

The new SingleFlip Lean draft proves the abstract one-sided reduction in (33) for ANY feasibility predicate and ANY downward-closed common-neighborhood test, without assuming that feasibility itself is downward closed. The graph-specific interpretation, cardinal-two reformulation, and (32) are the written proof, not an asserted kernel check.

## 2. Exact one-sided group ILP

Suppose a group of new rows is restricted to P or P\{u}, u in F_R. Use nonnegative integral multiplicities n_0 (unchanged) and n_u (flip at u). Color every edge between new vertices red. These rows and edges give a (k,k)-avoiding extension of G iff for every red clique S contained in P (INCLUDING the empty clique),

    n_0 + sum_(u in F_R\S) n_u <= k-1-|S|.             (34)

Indeed, the left side is precisely the number of new vertices whose red-neighbor row contains S. These vertices form a red clique, so the bound is necessary. Conversely any crossing red clique has old part S and at most that many eligible new vertices, while a blue clique can use at most one new vertex and is excluded by individual feasibility. The empty S excludes a purely new red K_k. If the original blue neighbor set Q contains a blue (k-2)-clique, every pair of these one-sided rows shares it, so all internal edges MUST be red in any avoiding extension; in that case (34) is exact even without preassigning the interface color.

In particular, for each red (k-2)-clique S in P, at least p-1 of the p new vertices must carry a flip inside S. If there are ell disjoint such S, then ell*(p-1)<=p (each row flips at most one vertex). Thus ell>=3 forces p<=1 and ell=2 forces p<=2. More generally, take nonnegative clique weights lambda_S such that for every flippable coordinate u in F_R, sum_(S contains u) lambda_S<=1. Summing gives (p-1)*sum_S lambda_S <= p-n_0. A fractional restricted witness packing of weight >2 already forces p<=1. A witness containing NO flippable coordinate forces p<=1 directly.

This uses only actual local witness cliques and allowed flips, not the overly broad ordinary transversal. It provides a deterministic finite optimization model with O(|P|) variables for a restricted row group. Different groups still require all crossing clique constraints; summing independent optima is an upper bound, not a construction.

## 3. Exhaustive Paley17 test

The executable single_flip_test.js enumerates all E with 1<=|E|<=9 and every v in E (666451 anchor instances). It enumerates each feasible Hamming-radius-one row and all unordered pairs INCLUDING repeated rows, tests each possible inter-new-vertex color exactly, and compares the result with (33). It also computes the maximum disjoint-witness matching in each retained color neighborhood. All exact pair tests agreed with the restricted transversal criterion; no robust-gate counterexample occurred.

For |E|<=5 there are 42789 anchor instances, and NONE admits any compatible pair of distance-one rows, although 19516 of these anchors fail the sufficient 3-disjoint-witness test (1904 at h=4, 17612 at h=5). In particular, even the first nontrivial edit options appearing at h=3 cannot coexist as a pair. Consequently no extension preserving only radius-one rows of deleted vertices can exceed h in this entire finite range: assign every new row to an anchor, then each fiber is at most one. This is stronger than the old full-pattern bound and verified exhaustively for this known critical graph only.

At h=6, only 272 of 74256 anchor instances admit any pair, all with a zero-size restricted transversal in one color (an unchanged row can be repeated). At h=7 there are instances with a genuinely new two-flip transversal. Positive pair capacity does NOT imply an extension of the whole retained graph by h+1, since other anchor fibers may conflict. The test preserves exact first-pair witnesses in single_flip_test.json. No asymptotic claim follows from this finite graph.

## 4. Remaining gap and next exact experiment

The next direction is restricted witness transversals of actual maximum-order graphs: investigate whether mixed-pin/critical-cover estimates can bound the number of anchors with tau_R^*<=2 or tau_B^*<=2 after sparse deletion. Equation (32) exposes an opposite-color common-neighborhood test at each candidate edit, and (34) converts surviving red witness counts into a finite packing dual. A nontrivial uniform census would sharpen the weak-anchor bottleneck (29), but no such asymptotic census has been proved here. The unrestricted far-row construction remains open. No value or convergence proof.

Verification: NearRows passed hosted run 47373695982 with 37 total audits across seven modules, zero warnings/errors, and only the allowed axioms. It is promoted unchanged. The finite test above was executed in the current session. SingleFlip is a fresh draft, not yet kernel verified. No independent subagent available; no full official check or upstream filing.
