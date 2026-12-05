# Conditioned Bernoulli one-color selection: product caps without read-load loss

Written research, not a solution of Erdős 77. Continue the full residual minimal rectangle model of OneColorSelection.md and PrioritySelection.md. R and B are red and blue nonempty rectangle families, with |A intersect B| <= 1 for every opposite-color pair. H is the set of interface pairs painted blue. All red rectangles must meet H; a blue rectangle is violated iff it is contained in H. The selected-pair Hall and capped endpoint argument applies to ANY probability law supported on red hitting sets, not just independent per-clause choices or shared priorities.

## 1. Exact conditioned-product formula (97)

Let X_v be independent Bernoulli(q_v), with 0<q_v<1; set H={v:X_v=1}. Let F be the increasing event that H meets every red A. Its probability is positive (all ones has positive mass). Sample from the product measure conditioned on F. This kills every red clause. Fix a blue B. Let G be the event that all red A disjoint from B are hit. For p in B let G_p be the event that all red A containing p are hit OUTSIDE B; these events depend only on variables outside B because of opposite linearity. Empty competitor sets make G_p impossible; empty incident families make G_p certain.

Conditional on all outside variables, F holds iff G holds and, independently for each p in B, either X_p=1 or G_p holds. Write f_p=q_p+(1-q_p)1_{G_p}. Then

    P(F)=E[1_G product_{p in B} f_p],
    P(B subset H,F)=P(G) product_{p in B} q_p,
    P(B subset H | F)=P(G) product q_p / E[1_G product f_p].    (97)

The first identity is exact even when the G_p overlap heavily; the second uses that forcing every B coordinate hits all incident red rectangles. No independence assertion about the G_p themselves is used.

## 2. Local product cap via Harris (98)

All functions 1_G,f_p are nonnegative and coordinatewise increasing functions of independent outside bits. For increasing f,g on n independent bits, E(fg)>=Ef Eg: induct on n, apply induction in each slice, and use the identity

    (1-q)a c+q b d - ((1-q)a+q b)((1-q)c+q d)
       = q(1-q)(b-a)(d-c) >= 0

where a,b and c,d are the two slice means and a<=b,c<=d by pointwise monotonicity. Iterating the two-function inequality for nonnegative functions yields E[1_G product f_p] >= P(G) product E f_p. In particular,

    P(B subset H | F) <= product_{p in B} alpha_p,
    alpha_p = q_p / (q_p+(1-q_p)P(G_p)).                       (98)

Here G_p can be evaluated on the entire independent cube: all incident competitors lie outside B, so alpha_p depends only on p and the red family, NOT on B. Thus (98) holds simultaneously for every blue rectangle with one fixed sampling law. Unlike the shared-priority read-load estimate, there is no read-load exponent or independence requirement between different competitor families.

For any S covering further endpoints, actual maximum order gives the same capped gate

    t-|Z| <= |S| + sum_{B : V(B) disjoint S} product alpha_p.

One can also use the exact (97) and optimize S as in (90). The elementary two-function proof is in the Lean draft below; the integration of the graph model with probability is written mathematics, not yet kernel checked.

## 3. Thin constraints and explicit local certificates (99)

P(G_p) is the reliability of the monotone hypergraph of competitor sets A minus {p}. It admits two concrete lower bounds:

    P(G_p) >= product_{A contains p} (1-product_{v in A minus p}(1-q_v)),
    P(G_p) >= max_{T hitting every A minus p} product_{v in T} q_v.

The first is repeated Harris on competitor-hit indicators; the second is the event every member of the chosen transversal T is present. For an empty competitor no transversal exists and the second bound is zero. A red singleton forces alpha_p=1 as required. A common competitor of arbitrary width/degree gives alpha_p <= q_p/(q_p+(1-q_p)q_x). More generally, for a thin rectangle family through p whose incident row and column competitors have small transversals T_row and T_col, and a remaining long family with union-bound miss probability eta, Harris gives

    P(G_p) >= (product_{v in T_row union T_col} q_v) max(0,1-eta).

This covers the thin part without using its raw rectangle count, conditionally on small competitor transversals. It does NOT prove that actual separated-scale extremal Ramsey graphs have such transversals. For long-long rectangles the same counting bound as PrioritySelection section 5 gives eta=exp(-Omega(k^2)) at sufficiently large constant q, but a uniform bound on the thin/singleton contribution is still missing.

Explicit strict comparison of blue event probabilities: R={{p,x},{q,x}}, B={p,q}; independent uniform per-clause choice gives 1/4, shared uniform priorities give 1/3. For uniform Bernoulli rate s, the red hitting event is x=1 or (p=q=1), hence (97) gives s^2/(s+(1-s)s^2)=s/(1+s-s^2). At s=1/4 this is 4/19 < 1/4. At s=1/2 it is 2/5 > 1/3. The cap (98) for each p is 1/(2-s), giving (2-s)^(-2), a valid but looser bound here. Conditioning can concentrate mass on other variables (in the example x), so this is not a universal improvement on the full endpoint objective; retain the best bounds.

## 4. Finite computational comparison

The accompanying conditioned_selection_test.js reuses the actual noncopy Paley17 retained embedding, clause minimalization, and peeling. It enumerates all Bernoulli assignments with integer weights at rates 1/4,1/2,3/4 in both orientations; checks the exact numerator identity in (97) by integer arithmetic; checks (98) and capped endpoint bounds; and compares with exact priority permutation DP and independent uniform choices on the same 1,000 residual samples. It independently verifies endpoint optimum against unreduced DPLL. Output:

```json
{
  "stats": {
    "cases": 1000,
    "nonempty": 476,
    "weightedAssignmentVisits": 417276,
    "exactFactorizationChecks": 7416,
    "productCapChecks": 7416,
    "conditionalBetterThanBothCapped": 14,
    "conditionalWorseThanBothCapped": 23,
    "conditionalBetterThanBothInteger": 0,
    "conditionalExact": 992,
    "productCapExact": 991,
    "priorityExact": 993,
    "independentExact": 992
  },
  "examples": []
}
```

These finite tests are not asymptotic evidence. In particular, the conditioned law need not dominate the previous approaches. The outstanding obstruction remains a graph-specific separated-scale construction of cap profiles or a different unconditional cross-scale theorem. Both parent holes remain.

Nine foundational source hashes were recomputed and matched STATE; exact receipts inspected for ThresholdCloning, CliqueDeletion, CommonNeighborhood, RamseyBounds, CoupledMoments, Support, JointWitnessHall, OneColorSelection and PrioritySelection. No independent subagent tool or local Lean executable was available. No official parent checker has been run.
