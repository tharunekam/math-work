# Exact Vega13 H2 proof plan

## Scope

Prove the registered pentagon-heavy H2 statement for the fixed 13-vertex graph Fin5 ⊕ Fin8. Preserve every weight hypothesis, the exact ordered-edge quadratic expression, and the existential half-mass vector. This does not settle the full Erdős128 conjecture.

## Mathematical decomposition

1. Decode the exact adjacency into a symmetric 13×13 rational matrix. Verify its edge table and independent sets against the Lean definition.
2. Use the prerequisite's general finite-vertex sparse-half construction: full weights on a finite set F, one partial vertex j, and zero elsewhere. Feasibility reduces to linear weight inequalities; the desired margin is a homogeneous quadratic polynomial.
3. Search a finite cover of the normalized H2 region using exact rational certificates. Available inequalities are nonnegative vertex weights, the three stated symmetry inequalities, positive pentagon excess, and all maximal-independent-set upper bounds. The global quadratic-density hypothesis can be used only in a separately justified polynomial certificate.
4. For each region, give an explicit witness and express its quadratic margin as a nonnegative rational combination of products of valid linear forms, optionally plus the valid global quadratic margin. Verify identities by ring and signs by standard Lean tactics.
5. Integrate the case cover and endpoint cases, compile the exact OMA.solution, run the unchanged official linter/checker, audit axioms, and independently review the same bytes.

## Work allocation

The root owns integration, exact signature, claims, durable commits, and publication. Claim audit develops region geometry and witness/certificate search. Lean environment adapts the general certificate-to-Lean witness construction and tests generic helpers after the claim is confirmed. Upstream audit independently investigates certificate geometry and verifies source fidelity. Files are kept disjoint.

## Evidence discipline

Numerical searches guide candidate selection but are never proof certificates. Every final coefficient and polynomial identity must be exact and kernel-checked. Do not use native_decide, custom axioms, altered checker gates, or weakened hypotheses. The initial skeleton contains one sorry and is not a verified result.
