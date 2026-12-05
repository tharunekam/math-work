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
