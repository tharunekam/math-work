# Iterated two-color interface core: deterministic elimination of lifted witnesses

2026-12-04. Written mathematical proof, not a kernel verdict or solution of Erdős 77. Continue the exact jointly feasible replacement model of JointWitnessHall.md, sections 1–5. Let C have N=R(k,k)-1 vertices; E is deleted, W is the new vertex set, t=|W|<=|E|. All prescribed edges on C and on (V\\E) union W agree on their common subgraph.

## 1. Compress the retained-clique multiplicity and peel the two-color core

Fix any near relation L subset E x W. Let P0=(E x W)\\L. For each color c, enumerate all candidate monochromatic k-cliques from (46) with at least one deleted and one new vertex, all prescribed edges of color c, and no crossing pair in L. Replace each candidate (D,B,S) by its nonempty rectangle D x B. Deduplicate identical rectangles of the same color. Denote the resulting two families F_red,F_blue. This compression is exact for whether a lift realizes a witness, not for counting all its retained cores. It eliminates the potentially enormous multiplicity of the i=j=1 term in (46).

For a subset P of interface pairs write A_c(P)=union{Q : Q in F_c, Q subset P}. Set

    P_(n+1) = P_n intersect A_red(P_n) intersect A_blue(P_n).       (47)

This is decreasing and reaches a fixed point P* after at most |P0| steps. For each removed pair p record its first removal stage n. At that stage, p belongs to candidate rectangles of at most one color wholly contained in P_n. Assign p the opposite color, or either color when neither is available. Give all surviving pairs arbitrary colors. Give pairs in L arbitrary colors as well.

**Elimination theorem.** Every monochromatic L-free witness in this lift has its entire interface rectangle contained in P*. Indeed, otherwise let Q be its rectangle and take a pair p in Q with earliest removal stage n. Then Q subset P_n, so the color c of Q was available at p in round n. Since p was removed, the other color was not available; its assigned color is opposite c, contradiction. This proof also works after any finite number of peeling rounds, treating that round's survivors as the core.

Consequently, a lift with all core pairs red has no blue L-free witness, and vice versa. Neither statement asserts the absence of red or blue witnesses that meet L. The eliminated pairs and the candidate family need not be independent; no random color estimate is used.

## 2. Exact matching gate

For every forbidden clique in the constructed lift choose a crossing pair in L when one exists. Otherwise choose any crossing pair in its core rectangle. By the checked selected-witness Hall lemma, these chosen pairs have a matching saturating W. Thus

    nu(L union P*) = t.                                           (48)

In particular, nu(P*) >= t-nu(L). This is stronger than using the one-round two-color ambiguity relation P1, and it avoids the i=j=1 retained-clique multiplicity entirely. It is a new upper-test strategy for (46), not a proof that the test fails for actual jointly avoiding far-row replacements. It is essentially pure-literal elimination of the exact monochromatic-rectangle constraint system, combined with the actual maximum-order Hall condition. No novelty claim for pure-literal elimination as a general algorithm.

A robust version: restrict the candidate families and P0 to E' x T, where E'=E\\U, T subset W, U subset E. Recompute their fixed point P*(E',T). Then

    nu((L intersect (E' x T)) union P*(E',T)) >= max(0, |T|-|U|).    (49)

Proof: do the lift on the restricted interface. For a witness involving only retained new vertices T and no deleted old endpoint U, choose a pair in the restricted L or core. For a witness on V union T that meets U, choose a crossing pair incident with U. Apply the selected-witness Hall theorem on V union T (the old order remains N), and discard matched edges incident with U, losing at most |U| edges. Equivalently use Hall deficiency on the graph with U removed. This proof does not require |T|=|E'|.

## 3. Degree-to-mixed-pin constraint inside the recurrent core

Every pair p=(e,w) in P* lies in a red candidate rectangle wholly contained in P* and in a blue one. Let d_E(w) be the number of E-neighbors of w in P*, and d_W(e) the number of W-neighbors of e. In either rectangle containing p we have |D|<=d_E(w) and |B|<=d_W(e). Hence both colors have a common retained clique of size at least

    q(p)=max(0,k-d_E(w)-d_W(e)).                                  (50)

This is a simultaneous constraint on the retained rows of e and w, not just agreement on many coordinates. If d_E(w)=d_W(e)=1, each of the two rectangles is the singleton {p}; both common retained (k-2)-cliques must exist. A core matching with many low-degree pairs therefore forces actual dual near-maximal common-clique certificates.

For an integer d>=2 with d<k, take any matching M of core pairs, and let M_low consist of pairs with d_E(w)+d_W(e)<=d. Put q=k-d. For each such pair choose a red q-clique S and a blue q-clique T of common retained neighbors. They are disjoint, since e sees them in opposite colors. Write n_E(S,T), n_W(S,T) for the counts of endpoints on their respective sides seeing every vertex in S red and every vertex in T blue. The actual mixed common-neighborhood Ramsey bound in the old and new avoiding graphs gives

    n_E(S,T),n_W(S,T) <= R(d,d)-1.

Injectivity of both matched endpoints gives

    |M_low| <= sum_(S,T) min(n_E(S,T),n_W(S,T)).                   (51)

For d=2 each certificate pair (S,T) is used by at most one edge of M_low, since R(2,2)-1=1. In particular (48) supplies at least t-nu(L) far matched edges, of which at most the number of high-degree endpoints can fail a chosen separate degree cap on both sides. This reduces the low-degree portion of the residual census to genuine paired-core occupancy rather than all monochromatic witnesses. The remaining high-degree portion requires a bound on the recurrent rectangle system; Hamming separation alone cannot provide it.

## 4. Concrete finite validation and strictness

The companion Python test constructs the actual candidate rectangles for identical-copy replacements in C5 and Paley17 (standard critical graphs for k=3 and 4), excluding either no pairs or the obvious copy matching L. It enumerates all k-sets, uses prescribed colors only, compresses rectangles, applies (47), constructs the eliminating assignment, and checks that every surviving monochromatic candidate is contained in the returned core. All 30 C5 deletion sets of sizes 1–4 are examined; 142 Paley17 deletion sets are sampled deterministically as specified in the script. Both choices of L are tested for each set.

With the copy matching excluded, ten C5 cases need two rounds, and fifteen of the Paley17 cases need three rounds. For C5 E=(0,1,2), the cardinalities go 6 -> 4 -> 0; for Paley17 E=(0,1,2,3,4), they go 20 -> 16 -> 0. Thus repeated peeling can be strictly stronger than one-round ambiguity on actual Ramsey-critical replacement examples. Because L already saturates W in these examples, they do not establish any growth inequality for a far-row construction.

Exact test source SHA-256 8349932e7b6dcfdebaaaa780df2f9b9d107f3c20d06501c882e48a8daef67965; output SHA-256 a901816b4db6287ecfd4acf48c44762bf1b218a15b3433d51b709b500043d4fb. Exit code 0.

## 5. Lean scope and outstanding problem

The pending InterfaceCore.lean development draft formalizes finite two-color peeling, the eliminating assignment after an arbitrary number of rounds, fixed-point stabilization, and the exact graph-level Hall consequence under the candidate-rectangle representation hypotheses. This last hypothesis is discharged in the written proof above; it is not yet a graph-construction theorem in Lean. The robust trimming and mixed-pin occupancy consequences (49)–(51) are written mathematics only. No independent subagent was available in this run.

Reused checked sources and receipts were read at bb5c1b24b9c0c9d9abdaef8b061e75406d62ed37. Fresh SHA-256 computation on the fetched bytes matched STATE and the receipts for ThresholdCloning.Checkpoint2, CliqueDeletion, CommonNeighborhood, RamseyBounds.Checkpoint3, CoupledMoments, Support, MixedPins.Checkpoint3 and JointWitnessHall. The two direct Lean dependencies are Support and JointWitnessHall. Do not change the verified helper records until the new pinned hosted check succeeds.

Next concrete question: bound the matching number of L union P* (or force a contradictory split between high-degree and low-degree matched pairs) for the proposed far-row construction at separated Ramsey scales. The low-degree bound (51) is not yet asymptotically small, and the core can be dense; the method may need stronger clause resolution beyond pure-literal peeling. Neither an unconditional relation forcing cluster-point uniqueness nor an explicit independent value has been established. No parent checker or submission.
