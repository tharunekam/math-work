# One-color witness-conditioned selection and capped endpoint census

New full-rectangle route, not a solution to the parent. No Horn-renamability or width truncation required. In the residual deleted-old/new interface after fixed endpoint cover Z of L, optionally peel the full recurrent core. Denote surviving deduplicated red forbidden rectangles by R and blue by B. Each is nonempty. Opposite-color rectangles intersect in at most one variable: their deleted-old sets are opposite monochromatic cliques and can share at most one endpoint, and so can their replacement sets. Thus the Cartesian product intersection has size at most one. The graph assumptions are those in JointWitnessHall.md and InterfaceCore.md.

## Exact one-color-conditioned lift (87)

Independently for every red rectangle A choose one p in A according to any probability mass function w_A(p) supported on A. Paint the union H of chosen pairs blue, all other core pairs red. Every red forbidden rectangle is killed deterministically, regardless of Horn-renamability. For p let

    q_p = 1 - product_{A in R : p in A}(1 - w_A(p)).

For a fixed blue rectangle B, the events p in H, for distinct p in B, depend on disjoint collections of independent choices: otherwise some A intersects B in at least two variables. Consequently the probability of a blue violation is EXACTLY

    Pr(B subset H) = product_{p in B} q_p.                       (87)

This is not an independent-edge assumption: chosen pairs outside a fixed B are generally dependent. Degenerate weights (including zeros) are permitted. Uniform choices give q_p=1-product(1-1/|A|). The entire proof remains valid with colors swapped. It is distinct from the old independent lift, which pays for violations of both colors, and the short-component conditional experiment, which conditions only on short clauses.

## Capped endpoint charge (88)

Choose in advance for each blue rectangle B one endpoint f(B) from either side of its support. After the sampled paint, delete all f(B) for violated B. Every surviving blue rectangle is satisfied; deletion cannot resurrect a killed red rectangle because rectangles touching deleted endpoints are discarded, not shortened. Reinsert peeled variables using the verified core extension rule (restrict the preexisting full-core extension to the surviving endpoints). This yields a feasible residual lift after deleting the set D of charged endpoints. Let g be the exact minimum extra endpoint-deletion cost after Z. For every draw g <= |D|, so

    g <= E|D| = sum_v Pr(exists violated B with f(B)=v)
      <= sum_v min(1, sum_{B : f(B)=v} product_{p in B} q_p).     (88)

For an actual maximum-order replacement, all feasible deletions cost at least t total endpoints by the Ramsey threshold. Hence g>=max(0,t-|Z|). Do not assume equality for an arbitrary fixed Z. Thus (88) is an unconditional necessary constraint on every choice of weights and endpoint selector. Optimize over weights and selector, or take the minimum across both orientations and the fair independent paint bound. The cap avoids multiplicity charges for heavily overlapping violations. This uses opposite-color linearity, not a universal CNF identity.

A sufficient separated-scale target is a choice of weights and endpoint selector with sum of capped loads < t-|Z|. Merely bounding individual q_p away from one is insufficient without controlling the blue width distribution; singleton rectangles can have q_p=1 and concentrated same-color clauses force large loads. No proof that actual extremizers admit the needed weights is known here.

## Private witness refinement (89)

Every inclusion-minimal transversal H of R has a private red rectangle A_p for each p in H (otherwise remove p), satisfying A_p intersect H={p}. The A_p are distinct. If a blue rectangle B violates this paint, each p in B has such a private red rectangle. In the actual graph, opposite monochromatic endpoint cliques additionally force the old and new endpoint intersections of A_p and B to be exactly the two endpoints of p. Hence every violated blue rectangle admits a distinct red witness fan indexed by all its crossing pairs, with both endpoint intersections prescribed. This is stronger structural information than a mere pairwise common-clique obstruction, but there is no bound yet on the density or overlap of the private fans.

Pruning any sampled H to an inclusion-minimal red transversal can only reduce blue violations. Thus (88) still upper-bounds expected charge after arbitrary such pruning. For a deterministic weight choice (each A selects one p), pruning gives a feasible optimization route without any independence hypothesis.

## Formalization boundary

OneColorSelection draft proves the deterministic selected-pair hit property, exact opposite violation criterion, injection of selected variables into choosing indices, and disjoint index supports from opposite linearity. Product-measure argument, private fan and graph application remain written mathematics. No full convergence or value claim.

## Executed finite validation

Enumerate all mixed 4-cliques in the documented noncopy Paley17 replacement, deduplicate candidate rectangles, peel, and compute exact endpoint cost via exhaustive endpoint subsets and independent DPLL. In each orientation check opposite-color linearity and use uniform choices; whenever the product of choice counts is <=10000, enumerate every choice tuple and check (87) against the empirical exact ratio for each opposite-color rectangle. Compare (88) with exact optimum, fair independent paint and full-core matching. The deterministic selector assigns each opposite rectangle to its currently highest-load endpoint on each side and takes the better side. Floating comparisons use 1e-9 tolerance, not proof certificates.

```json
{
  "counts": {
    "cases": 1500,
    "nonempty": 740,
    "exactProbabilityOrientations": 2703,
    "enumeratedSelections": 513227,
    "strictImprovementOverFair": 517,
    "strictImprovementOverUncapped": 439,
    "strictImprovementOverCoreMatching": 364,
    "exactBound": 1306
  },
  "examples": [
    {
      "es": [
        9,
        7,
        1
      ],
      "ws": [
        1,
        10,
        0
      ],
      "g": 1,
      "fair": 4.3125,
      "core": 3,
      "raw": 2.625,
      "charge": 1.8125,
      "bound": 1
    },
    {
      "es": [
        5,
        8,
        9,
        10
      ],
      "ws": [
        9,
        0,
        1
      ],
      "g": 1,
      "fair": 3.4375,
      "core": 2,
      "raw": 2,
      "charge": 1,
      "bound": 1
    },
    {
      "es": [
        8,
        2,
        9,
        5
      ],
      "ws": [
        4,
        7,
        2
      ],
      "g": 2,
      "fair": 8.9375,
      "core": 3,
      "raw": 8.308641975308639,
      "charge": 2.333333333333333,
      "bound": 2
    },
    {
      "es": [
        6,
        3
      ],
      "ws": [
        1,
        0,
        6,
        7
      ],
      "g": 1,
      "fair": 5.375,
      "core": 2,
      "raw": 5.328125,
      "charge": 1.65625,
      "bound": 1
    },
    {
      "es": [
        7,
        0,
        8
      ],
      "ws": [
        6,
        5,
        3
      ],
      "g": 2,
      "fair": 6.625,
      "core": 3,
      "raw": 7.48046875,
      "charge": 2,
      "bound": 2
    }
  ]
}
```

Strict improvement over uncapped count does not by itself guarantee improvement over core matching. Use the minimum of all valid upper bounds. These are finite Paley17 residual instances, not separated-scale evidence.
