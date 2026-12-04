# Signed SCC localization and compatible killer transversals

2026-12-04. Continuation of (59)-(64), written mathematics, not a parent theorem.

## 1. Localize the exceptional short relation to contradictory SCCs

In the signed implication graph of the current unit/binary constraints, let B be the interface pairs p for which (p,0) and (p,1) lie in the same SCC. Delete only clauses meeting B. The remaining signed implication graph is a subgraph of the original on literals of pairs outside B. It cannot contain mutually reachable opposite literals: the paths would also exist in the original, contradicting the choice of B. By the SCC assignment proof of ShortCoreComponents, the residual system is satisfiable. Thus one may replace the entire unsatisfiable variable-component charge M1 in (59) by B. This cannot increase the matching charge. Opposite literals reverse paths, so any SCC containing a complementary pair is invariant under negation: if a reaches x and x reaches a, then neg x reaches neg a and neg a reaches neg x, hence neg x belongs to the same SCC. All variables of that SCC are bad, but good SCCs in the same undirected component need not be removed.

More precisely, for any deletion set D of variables, satisfiability of the unhit short clauses is equivalent to D hitting the union of variable supports of every pair of opposite directed paths in the original graph. Necessity: a surviving pair certifies contradiction. Sufficiency: any contradiction after deletion supplies two original paths avoiding D. Paths may be chosen simple. It is enough to enumerate such pairs within original self-complementary SCCs. This gives an exact branching algorithm for minimizing the *endpoint matching number* of the charge: find a residual contradiction, branch by adding one variable from its path-union, and stop at satisfiability. Along each branch matching number is nondecreasing; prune when the current relation already costs at least the best known solution. This does not assume that a small deletion set exists.

Example of strict localization: unit clauses force x both colors; add binary prohibition (x,y) of red and (y,z) of blue. The undirected component contains x,y,z, but the only contradictory variable is x. Removing x leaves a satisfiable clause on y,z. In an interface these can be three pairs in a single star. This is an abstract constraint example, not a claimed realizable extremal Ramsey graph.

## 2. Extend any satisfying paint by a consistent reachability closure

Let F be the residual satisfiable short formula and let f be ANY satisfying paint. For pins T, define H = all literals reachable from T, including T. If no a,b in T satisfy a ->* neg b, H is consistent (the contraposition argument of (61)) and forward closed. Define g by forcing all literals of H true and leaving f unchanged on variables outside H and neg H. To check an implication a -> b with a true in g, if a is forced then b is forced. Otherwise a and neg a are not forced, so a was true in f; b was true in f. If b is false in g, neg b must have been forced, and its contrapositive path forces neg a, contradiction. Thus g satisfies F. This constructive proof of (61) requires only a starting satisfying paint, not a second SCC ordering or assignment-space enumeration.

## 3. Exact simultaneous long-clause elimination by independent transversals

After the short cleanup, use only long clauses avoiding the charge. Prune impossible clauses and optionally compress compatible ones by (62)-(63). For a clause i of color c_i and nonempty reduced variable set K_i, define a killer literal (p,1-c_i), p in K_i. Keep only eligible killers, i.e. those with no path to their complement. If a group has no eligible killers, the clause is forced in every short-satisfying paint and must be charged or handled by a different short system.

Construct a conflict graph on the *tagged* eligible killers, one group per long clause. Distinct groups' killers a,b conflict iff a ->* neg b. This relation is symmetric by contraposition, including the case of opposite choices on the same variable (the reflexive path). For any subfamily of clauses, there exists a short-satisfying assignment killing all of them iff there is a transversal selecting one eligible killer per group with no conflict edges. Forward implication: take any literal that actually kills each clause; path soundness excludes all conflicts, including self-conflict. Reverse implication: the chosen pins are compatible by the definition, so the closure override in section 2 produces one common paint satisfying every selected killer. This is an exact reduction, not an independence assumption. It applies to the compressed clauses without asserting that the compressed supports remain rectangles.

A greedy sufficient gate: if the groups are processed in a chosen order, and for every group i the sum over earlier groups j of the maximum (over a in group j) of the number of neighbors of a in group i is < |group i|, then a compatible transversal exists. Each previous choice forbids at most its summand; the union cannot exhaust group i.

A second gate handles dense ordering dependencies. Trim groups to m eligible killers each, with conflict graph maximum degree D (counting tagged occurrences in other groups). For D=0 the selection is immediate. Otherwise choose a killer uniformly independently from each group. For every conflict edge define the event that both its endpoints were selected. Its probability is 1/m^2, and it is independent of all events whose group indices are disjoint. There are at most mD edges incident to the choices in each group, so each event has at most 2mD-1 neighbors. Set x=1/(4mD). Bernoulli's inequality gives (1-x)^(2mD-1) >= 1-(2mD-1)x > 1/2. Therefore x(1-x)^(2mD-1) > 1/(8mD). If m>=8D, the ordinary symmetric local lemma supplies a conflict-free transversal. For completeness, the local lemma follows from the conditional probability induction already given in BalancedCoreLift section 4, using ordinary independence for nonneighbors. A sharper admissible bound follows by optimizing x; this simple threshold avoids any rounding issues.

For the actual maximum-order replacement, let M include the short charge B (or any successful deletion set), plus one original interface pair from every long clause set aside (including empty eligible groups). If every other group admits the greedy or local-lemma transversal, then the resulting paint realizes only clauses meeting M. Apply (64) or the verified ShortCore Hall theorem to get

    t - nu(L) <= |Z| + nu(M).                                      (65)

The long-group conflict test is in terms of signed reachability, not raw retained clique multiplicities or independent interface edge events. It identifies a distinct obstruction: after removing bad SCCs and charging groups with inadequate eligible killers, any remaining deficit requires a failed independent-transversal test (e.g. a tagged killer with many reachable complementary choices relative to group size). It is not an asymptotic bound on that reachability load.

A caution: individual realizability or killability does not imply simultaneous killability. Take two disjoint red long stars, each with three variables, and blue binary prohibitions between every pair of variables from different stars. The stars share their endpoint, and all red/blue clauses intersect in at most one variable. Each long clause can be killed separately, but killing both would give two blue variables forbidden by a cross binary clause. The conflict graph is complete bipartite between the two killer groups, explaining the obstruction. This abstract example respects the rectangle intersection geometry, but no claim of realization in an extremal graph is made.

## 4. Verification and frontier

Recomputed SHA-256 of nine exact frozen sources at 3656ed25d5fdb7e0cc35edf37b250f0b552ee02a (ThresholdCloning.Checkpoint2, CliqueDeletion, CommonNeighborhood, RamseyBounds.Checkpoint3, CoupledMoments, Support, JointWitnessHall, InterfaceCore, ShortCore). All matched STATE and their actual receipts; the last hosted receipt has 17 passing declaration audits. The new draft formalizes signed contraposition, concatenation, pin compatibility via closure override and its simultaneous-killer consequence. It is not yet kernel-checked. Local Lean is absent and direct git networking fails DNS; the existing pinned hosted development checker is used. No independent subagent tool available.

The separated-scale missing estimate is now a bound on the matching cost of self-complementary SCC separators and charged long groups, or a graph-specific bound on tagged killer conflict degrees enabling (65) with cost below delta. No such estimate has been obtained. No unconditional whole-sequence convergence, explicit value, official parent check or upstream submission.

## 5. Executed finite validation

The exact companion JS function bodies were executed, including the original 619 critical graph/prefix cases and 500 reproducible small synthetic formula tests. The synthetic cases compare exact compatibility, closure override, SCC-only deletion and independent-transversal existence against exhaustive Boolean assignment enumeration. The critical cases compare the (64) whole-component/greedy-hit charge with SCC localization plus greedy compatible killer selection, and check every realized rectangle and Hall bound. See [test source](killer_transversal_test.js) and [actual output](killer_transversal_test.json). Results:

```
{
  "C5": {
    "cases": 105,
    "sccStrict": 0,
    "sccMatchingStrict": 0,
    "better": 0,
    "worse": 0,
    "groupCount": 0,
    "killerPins": 0,
    "best": null
  },
  "Paley17": {
    "cases": 514,
    "sccStrict": 15,
    "sccMatchingStrict": 3,
    "better": 3,
    "worse": 0,
    "groupCount": 0,
    "killerPins": 0,
    "best": {
      "E": [
        0,
        1,
        3,
        6
      ],
      "l": 3,
      "old": 4,
      "new": 2,
      "drop": 2,
      "B": [
        3,
        7,
        11,
        12,
        13,
        14,
        15
      ],
      "C": [
        3,
        7,
        11,
        12,
        13,
        14,
        15,
        1,
        4,
        6,
        9,
        2,
        8
      ],
      "M": [
        3,
        7,
        11,
        12,
        13,
        14,
        15
      ]
    }
  },
  "synthetic": {
    "cases": 500,
    "unsat": 0,
    "strict": 0,
    "pinChecks": 5000,
    "compatible": 3823,
    "transversalChecks": 500,
    "successfulTransversals": 417,
    "craftedCases": 2
  }
}
```

These finite samples are tests, not proofs of the separated-scale estimate. No dominance is claimed if either test produces a worse matching bound; retain the minimum of all valid certificates.
