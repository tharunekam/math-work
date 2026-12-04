# Short-clause component elimination and conditional long-rectangle census

2026-12-04. Written mathematics continuing InterfaceCore.md and BalancedCoreLift.md. The parent Erdős 77 remains open. This uses joint feasibility and actual maximum order, not an arbitrary random avoider.

## 1. Component-local elimination: not all short clauses are exceptional

Use the notation of (47)-(58): old deleted vertices E, jointly feasible replacement W, t=|W|, near relation L, delta=t-nu(L), fixed core Q=P*. Trim endpoints Z, and restrict to rectangles contained in the residual interface; any realized rectangle with an endpoint in Z can be charged to Z. Let M0 be ANY designated exceptional relation (for example, a greedy hitting set of all rectangles of size >=3). Ignore clauses meeting M0, since their witness can be charged to a pair in M0. For now assume every unhit rectangle has cardinal at most two.

Encode a forbidden monochromatic rectangle {p,q} of color c as the two implications
    (p,c) -> (q,1-c),   (q,c) -> (p,1-c),
where singleton {p} is encoded by p=q. A literal (p,b) means that the paint at p is b. Take connected components of the undirected variable graph joining p,q for a binary clause; isolated unit-clause variables are components too. In each component test the usual two-literal implication graph. It is satisfiable iff no variable has both literals in the same strongly connected component (SCC).

Here is the exact proof, to avoid using a solver as an oracle. If opposite literals mutually reach each other, whichever literal holds implies its negation, impossible. Conversely the implication edges are closed under contrapositive. Topologically order SCCs by increasing index along edges. When no variable has opposite literals in the same SCC, choose (p,b) true exactly when its SCC index exceeds the complementary SCC index. If a true literal u implies a false literal v, the indices satisfy i(not u)<i(u)<=i(v)<i(not v)<=i(not u), contradiction. Thus all implications, hence all short clauses, are satisfied.

Let M1 contain all variables in unsatisfiable connected variable components. On every other component choose a satisfying assignment independently, and on M0 union M1 arbitrary colors. Reinsert eliminated core variables using the first-removal assignment (47). For every forbidden clique choose a crossing pair in L if possible, otherwise one incident to Z, otherwise a pair in M0 union M1. This exhausts all possibilities by construction. The already checked selected-witness Hall theorem gives the exact gate
    delta <= |Z| + nu(M0 union M1).                              (59)

This handles high-degree core components that are nevertheless short-clause satisfiable, including stars, and does not charge every short rectangle as exceptional as (58) does. It does not assume that all actual Ramsey cores are sparse. If an unhit short system is unsatisfiable, a certificate consists of two paths between opposite literals of one variable, each of length at most 2s-1 in a component on s variables (take simple paths). For singleton-free short systems each step flips the literal bit, so the two paths project to odd-length closed alternating walks of rectangle constraints. Every binary rectangle is a star in the actual interface; opposite-color binary clauses cannot have the same variable pair by the opposite-intersection property in BalancedCoreLift. This certificate isolates an exact graph-specific obstruction, not a claim that every alternating walk is impossible in an extremal graph.

## 2. Conditional product census of higher rectangles

Do NOT require M0 to hit all long rectangles. Construct M1 from the remaining short system exactly as above, and let M=M0 union M1. Let C range over the satisfiable components of the residual short variable graph (including isolated unconstrained variables). Choose any probability distribution mu_C supported on its satisfying assignments, independently over C. Paint M arbitrarily and extend the resulting core paint by (47). Every realized L-free witness avoiding Z either meets M or corresponds to an unhit long rectangle K of color c. For such a rectangle put
    a_(c,K,C)=mu_C({paint: paint(p)=c for all p in K intersect C}),
    pi_(c,K)=product_C a_(c,K,C).
Empty intersections contribute 1. Independence across components proves that pi_(c,K) is exactly its realization probability, even though its variables within a component can be highly correlated. For each long rectangle fix one representative pair p_(c,K) in K. For any sampled assignment Hall gives
    delta <= |Z| + nu(M) + number of realized unhit long clauses.
Taking expectations yields
    delta <= |Z| + nu(M) + sum_(c,K) pi_(c,K).                   (60)
A sharper variant groups representatives: for each distinct representative p use the probability of the union of all corresponding realized events. The sum of these probabilities bounds the expected number of distinct representative pairs, which bounds their matching number. In particular, a rectangle with incompatible projection on any satisfiable component contributes exactly zero, irrespective of its raw retained-clique multiplicity or size. Formula (60) differs from independent edge LLL: every short constraint is already enforced except the charged components. If the right side is strictly below delta, the proposed jointly feasible replacement is impossible.

## 3. Actual finite test

The companion short_core_test.js enumerates exact candidate rectangles for C5 (k=3) and Paley17 (k=4) identical-copy replacements. For each deletion E of size 1..4 (all C5 sets; the first 40 lexicographic sets per size on Paley17) and each prefix L of the copy matching, it peels the core, greedily hits long clauses by maximum frequency, and tests each remaining short component by exhaustive Boolean assignments. Exhaustive local solving is used only because these test components have at most 16 variables; the polynomial SCC criterion above applies generally. It checks the actual produced paint against every core clause and the Hall-deficit gate. Pair index i*h+j means (E[i], W[j]).

C5: 105 cases, 5 strict reductions of the core matching bound. Paley17: 514 cases, 50 strict reductions, all with a long rectangle in the original core. In the Paley17 case E=(0,1,3,16), L the first three copy edges, nu(Q)=4 but the selected exceptional relation is only pair index 15, so nu(M)=1, exactly delta=1. This is strict even with positive deficit and high-order clauses. The finite checks do not establish an asymptotic bound; they verify the construction on actual critical graphs.

## 4. Formalization and remaining target

The draft ShortCore.lean extends (47) to lift ANY prescribed core paint without changing it, proves the actual selected-witness Hall implication for an arbitrary exceptional relation, and proves the short implication and two-way path contradiction. The SCC completeness, random component factorization and finite tests are written mathematics / computation, not part of its kernel audit. The eight reused sources (cloning, deletion, common neighborhood, Ramsey bounds, coupled moments, Support, JointWitnessHall, InterfaceCore) were fetched at 68d47006399cc32ed5bb3c234ae6a2543742e23f and their recomputed SHA-256 values matched STATE and prior receipts. The three direct hosted dependencies have their exact pinned hashes checked. No independent subagent or local Lean binary was available; the existing hosted pinned compiler is the verification route. The new draft is not promoted until an actual clean compiler and axiom receipt arrives.

Next obstruction: bound nu(M) for unsatisfiable short components plus the conditional long-clause sum in (60) at separated scales. An upper bound on raw rectangle count or on component size alone is not sufficient. The present theorem excludes some candidate lifts, not all far-row constructions, and does not give an unconditional root limit or explicit answer. No official parent check or upstream submission.
