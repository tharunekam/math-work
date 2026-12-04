# Defect-graph route and its unresolved scale

Let G be a finite C4-free graph on N vertices, with adjacency matrix A. For distinct v,w their number of common neighbors is at most one. Define E(v,w)=1 exactly when v != w and they have no common neighbor; E is a simple graph adjacency matrix.

Over the integers the entrywise identity is

A^2 + E = diag(deg(v)-1) + J,

where J is the all-ones matrix. On the diagonal this is deg(v)=deg(v)-1+1; off the diagonal it is the zero-or-one codegree dichotomy.

For a d-regular graph, E has constant degree r=N+d-1-d^2 and commutes with A. The row-sum identity gives r; commutation follows from A commuting with J and the constant diagonal matrix. This reduces the regular small-excess cases to a joint spectral problem, but does not by itself solve the arbitrary-deficit target. Candidate Lean proofs: W18Defect.square_add_defect, regular_defect_degree, regular_commute. Their compilation status is recorded separately; no kernel success is inferred from the paper proof.

For nonregular G with minimum degree d, put e_v=deg(v)-d and N=d(d-1)+1+r. The exact defect row degree is

deg_E(v) = r - (d-1)e_v - sum_{u adjacent to v} e_u.

Thus (d-1)e_v + sum_neighbor e_u <= r. This keeps the full degree-excess vector, instead of discarding it in the usual Moore bound. The average excess and the missing-codegree graph are coupled. A potentially useful next step is to exploit this relation together with integer spectral constraints when r=O(d); that step is open.

## Why known stability does not complete this argument

He, Ma, and Yang, *Some exact results on 4-cycles: stability and supersaturation* (arXiv:1912.00986v4; CSIAM Trans. Appl. Math.4(1),2023), show polarity stability at order q^2+q+1 for graphs within approximately q/2 of the extremal edge number, for large even q. The minimum-degree assumption q-C only forces an edge bound which can lie on the order of (C+1)q^2 below extremal. This is outside that theorem's hypotheses by a factor growing with q. We cannot replace the remaining combinatorial obligation with an unsupported projective-plane completion assumption.

Source: https://arxiv.org/abs/1912.00986 .

## Relation to the original target

The desired saving c corresponds to degrees near sqrt(n)-c on N=n+d vertices; r is then on the order of (2c+2)d. Classifying a fixed small defect degree, or proving a one-unit Ramsey improvement at infinitely many n, does not establish the unbounded saving demanded in Erdos552(ii).

## Exact nonregular commutation identity

Writing D=diag(deg(v)-1), the identity E=D+J-A² gives

(AE-EA)(v,w)=(deg(v)-deg(w))(1-A(v,w)).

Indeed, (AJ-JA)(v,w)=deg(v)-deg(w), and (AD-DA)(v,w)=A(v,w)(deg(w)-deg(v)); the cubic terms cancel. Consequently adjacency and defect commute entrywise at every adjacent vertex pair, even without regularity. For nonadjacent pairs, their failure to commute is exactly the degree difference. This preserves a structural constraint lost by replacing all degrees with the minimum. Candidate declaration: `W18Defect.commutator_entry`; the added declaration remains unverified until the next CI pass. The preceding eight Defect declarations passed CI2.
