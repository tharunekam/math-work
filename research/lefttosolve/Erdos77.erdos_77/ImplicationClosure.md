# Implication closure and exact compression of long interface rectangles

2026-12-04. Written proof continuing ShortCoreComponents.md. This is a substantive refinement of the conditional census (60), not an independent answer to Erdős 77.

## 1. Exact compatibility of multiple pins with satisfiable short constraints

Let F be any satisfiable finite short (unit or binary) clause system, and write a ->* b for reachability in its signed implication graph. For any set T of required true literals, a satisfying assignment realizing all of T exists if and only if
    there are no a,b in T with a ->* not b.                     (61)

Necessity follows by implication soundness. For sufficiency take the reachability closure H of T. If H contains y and not y, choose a,b in T reaching y and not y respectively. The contrapositive of the latter path gives y ->* not b, so a ->* not b, contradiction. Thus H is consistent and forward-closed. Fix all H true and their complements false. No implication can go from H to the unset literals by closure; none can go from an unset literal u to a false fixed literal v, since the contrapositive edge from not v in H would force not u into H. The implication subgraph on unset literals still has contrapositive symmetry and no SCC containing complementary literals (because the original system was satisfiable). Topologically assign its opposite SCCs as in ShortCoreComponents. All implications are then satisfied: those with false antecedents or true consequents are automatic, and all other cross-boundary cases were excluded. This proves (61), including singleton pins.

In the actual interface, first charge all unsatisfiable short components to M1 as in (59), leaving a satisfiable system F on the other variables. Consider a long monochromatic rectangle K of color c disjoint from M1. Use T={(p,c):p in K}. Formula (61) says that K can NEVER be realized under F exactly when
    exists p,q in K: (p,c) ->* (q,1-c).                        (62)
Thus these long rectangles have exactly zero probability under every short-satisfying distribution, not just under one selected assignment. This test needs no enumeration of retained common cliques or Boolean assignments and can be computed by implication reachability. The same holds when a long clause meets several short components; a witness of (62) must be within one component.

## 2. Compress a compatible long rectangle before charging it

For a long K not excluded by (62), collapse the literals in T according to SCC equality. The SCC reachability relation is a partial order. Choose one representative of each minimal SCC among the SCCs meeting T, ordered so upstream implications precede downstream ones. Let K' be the chosen pairs. Every literal in T is implied by at least one chosen representative: in the finite restricted poset, descend to a minimal element. Hence for every F-satisfying paint,
    all K has color c iff all K' has color c.                   (63)
In particular K' is nonempty, contained in K, and may have far fewer variables. This is exact on the satisfying assignment space; K' need not itself be a candidate rectangle. Representatives still belong to the original witness rectangle, so can be selected for the Hall argument.

Construct the exceptional relation M2 as a hitting set of the reduced sets K' over all compatible unhit long clauses (not their original rectangles). Paint every satisfiable short component by ANY satisfying assignment, even on M2; this point is important. M2 is a charging relation, not a set of unconstrained variables. Paint M1 arbitrarily. Then any realized short clause meets M1, and any realized long clause either meets M1 or is compatible and contains its chosen K', which meets M2. The Hall theorem proves
    delta <= |Z| + nu(M1 union M2).                            (64)
Here an arbitrary initial charging relation can also be included, restricting short and long systems to clauses avoiding it. Never discard the satisfiable short constraints on M2 after using them for compression. Doing so invalidates (62)-(63).

This yields another deterministic upper certificate, which can be combined by taking the minimum with (59). Neither strategy dominates every instance: (59) may first hit a long clause and thereby break a short conflict component, whereas (64) can exploit stronger retained implications. Further, if all surviving long clauses compress to size <=2, they can be adjoined to the short formula on the fixed uncharged pair universe. Exact logical equivalence relative to the old short system is preserved, so iteration either yields a short contradiction, solves the entire residual system, or leaves genuine longer constraints. Derived binary clauses are not necessarily rectangles and must NOT be assumed to satisfy the original opposite-color intersection property. No new asymptotic claim follows without controlling this derived system.

## 3. Finite comparison and verification scope

The companion implication_core_test.js uses the same 619 actual critical graph/prefix cases as ShortCoreComponents. It computes exact implication reachability and cross-checks satisfiability and (62) against exhaustive component assignments. It additionally verifies (63) for all assignments of every relevant component and checks the actual produced paint and matching gate. Results: {"C5":{"trials":105,"strict":5,"better":0,"worse":0,"checked":0,"pruned":0,"compressed":0,"best":null},"P":{"trials":514,"strict":20,"better":11,"worse":39,"checked":44,"pruned":44,"compressed":0,"best":{"E":[0,1,3,7],"l":4,"baseline":2,"newBound":0,"drop":2,"M":[],"M2":[]}}}.

Both deterministic procedures can be evaluated and the better bound used. In particular any strict decrease of the Hall upper certificate with positive deficit is evidence of a stronger finite obstruction, not of parent convergence. The current hosted ShortCore check 47414498016 is still in progress; this new written result is beyond that draft's scope. No second overlapping compiler job was launched. No independent subagent available. The next mathematical target is a separated-scale control on the remaining compatible minimal-literal sets and unsatisfiable components. Neither explicit answer nor root convergence is established.
