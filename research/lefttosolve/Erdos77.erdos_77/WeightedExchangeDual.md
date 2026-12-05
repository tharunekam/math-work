# Exact weighted exchange optimization and its dual obstruction

Written research following ExchangeCompression.md; no complete Erdős 77 solution.

## 1. Exact two-level weight identity (104)

Use the entire finite opposite-linear rectangle system with an arbitrary prescribed near relation L. Let gamma be the minimum endpoint deletion cost covering L and leaving a satisfiable full rectangle system. For positive variable weights w let Q_w be the w-incompressible blue rectangles (101), computed BEFORE endpoint deletion. Let tau(L,Q_w) be the minimum endpoint set covering L and meeting the endpoint support of each B in Q_w. Then

    gamma = min_{w>0} tau(L,Q_w),                               (104)

and two-level integer weights in {1, |P|+1} suffice, where P is the full interface variable set.

Lower bound: choose a minimum-weight red hitting set H. Every violated blue clause is in Q_w by the strict exchange lemma. Any endpoint cover counted by tau leaves a satisfiable paint and covers L, so gamma<=tau for every w.

Upper bound: let Z be optimal for gamma and H_0 a satisfying blue paint on the surviving variables. Extend it to H*=H_0 union all variables incident to Z. Every red clause is hit: either it survived and is hit by H_0 or it touches Z and contains an incident variable. Any blue B disjoint from Z has a point p not in H*. Take T=H* minus B. Every red A containing p intersects H* and, by opposite linearity, its intersection with H* lies outside B. Thus T hits every such red A. Give weight 1 to H*, weight |P|+1 to the complement. Then w(T)<=|P|<w(p)<=w(E_B(T)), so B is compressible. Hence Z covers all Q_w and L. This proves the reverse inequality. Empty interfaces are harmless; when no clauses remain both sides are the minimum cover of L.

This is an exact reformulation, NOT an easier unconstrained asymptotic estimate. In particular arbitrary optimizing weights are tantamount to solving the full endpoint feasibility problem. The intended useful restriction is a simple, independently constructed graph-specific weight profile (e.g. common retained clique risk or endpoint-structured weights).

## 2. Dual obstruction for chosen local exchanges (105)

For each blue B to be eliminated, choose a nonempty C_B subset B and T_B outside B meeting every red clause containing any p in C_B. Write a_B = 1_{C_B}-1_{T_B} in real variable space. There exists one strictly positive weight vector making every chosen exchange strict iff there is NO nonzero nonnegative family lambda_B such that

    sum_B lambda_B 1_{C_B} <= sum_B lambda_B 1_{T_B}
    coordinatewise.                                            (105)

Proof: necessity follows by multiplying a_B dot w>0 by lambda_B and summing. For sufficiency, apply the strict homogeneous theorem of alternatives (Gordan's theorem) to the matrix whose rows are a_B and the coordinate unit vectors. Failure of A w>0 and w>0 gives nonnegative multipliers (lambda,mu), not all zero, with sum_B lambda_B a_B+mu=0. Lambda cannot vanish, since then mu=0. This is exactly the obstruction in (105). Conversely such an obstruction rules out all strictly positive w. For a finite rational system feasibility can be certified by rational weights scaled to make every strict gap and every weight at least one.

For an actual maximum-order replacement after an endpoint cover Z of size <t, no chosen collection covering every residual blue rectangle can satisfy the strict weight inequalities. Thus either some blue rectangle has no local competitor transversal certificate, or EVERY such complete choice admits the nonnegative balanced exchange obstruction (105). If a certificate construction can force a topological ordering in which all T_B vertices lie strictly below some C_B vertex, sufficiently superincreasing weights give a contradiction. This is a precise target for structured thin and thick constraints, not an assertion that their actual dependency graph is acyclic.

## 3. Finite structured-weight tests

The experiment considers the same 1,000 noncopy Paley17 residual samples. It tests five positive weights based only on uniform cost, blue clause load, red-normalized blue load, and incident endpoint load, separately in both orientations. It compares strict exchange and global-minimum red support against exhaustive endpoint optimization and previous priority/independent bounds. It also uses an optimal residual paint solely to verify the exact two-level identity (104); that oracle profile is NOT included in the structured-weight performance counts.

```json
{
  "stats": {
    "cases": 1000,
    "nonempty": 476,
    "weightProfiles": 12000,
    "weightedExactExchange": 990,
    "weightedExactTight": 995,
    "uniformExactExchange": 956,
    "uniformExactTight": 973,
    "weightedStrictImprovementExchange": 35,
    "weightedStrictImprovementTight": 22,
    "weightedBeatBothPriorInteger": 6,
    "twoLevelExactChecks": 2000,
    "minimumWeightAssignments": 13776
  },
  "examples": [
    {
      "es": [
        8,
        7,
        10,
        9
      ],
      "ws": [
        9,
        0,
        6,
        4
      ],
      "g": 1,
      "e": 2,
      "k": 1,
      "ue": 2,
      "uk": 1,
      "pri": 2,
      "ind": 2
    },
    {
      "es": [
        2,
        10
      ],
      "ws": [
        5,
        0,
        4,
        7
      ],
      "g": 0,
      "e": 0,
      "k": 0,
      "ue": 1,
      "uk": 1,
      "pri": 1,
      "ind": 1
    },
    {
      "es": [
        0,
        8,
        5,
        6
      ],
      "ws": [
        0,
        7,
        2,
        9
      ],
      "g": 2,
      "e": 3,
      "k": 2,
      "ue": 3,
      "uk": 3,
      "pri": 3,
      "ind": 3
    },
    {
      "es": [
        3,
        0,
        7,
        8
      ],
      "ws": [
        1,
        8,
        3,
        10
      ],
      "g": 1,
      "e": 2,
      "k": 1,
      "ue": 2,
      "uk": 2,
      "pri": 2,
      "ind": 2
    },
    {
      "es": [
        2,
        0,
        10
      ],
      "ws": [
        4,
        5,
        10,
        2
      ],
      "g": 0,
      "e": 1,
      "k": 0,
      "ue": 2,
      "uk": 2,
      "pri": 1.5,
      "ind": 1.5
    }
  ]
}
```

All assertions passed. This is finite algorithmic evidence, not asymptotic progress on the parent limit. The two-level identity shows why unrestricted optimization is not a solution. Next: derive graph-specific local exchange witnesses and a global acyclicity/dual exclusion or cap inequality at separated scales; neither target hole is closed.
