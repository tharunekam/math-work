# Ten-point critical linear spaces with one four-point block

The target is `Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H3`. For a pairwise linear family of subsets of `Fin 10` with a unique block of size four, give intersecting blocks distinct colors in `Fin 10`.

The stronger accepted construction is @orangekj’s proof in upstream PR #170339, based on @zarnab222-dev’s catalog and coloring framework in PR #1617 and Neil Hindman’s finite-design theorem. It classifies 2,100 configurations with a designated four-point block and certifies a proper coloring on each. The contribution here is the implication needed by the other registered reduction. The catalog and the colorings retain their original attribution.

1. Introduce the family, its minimum block size, pairwise intersection bound, coverage, critical subfamily, block count, large-block count, maximum block size and uniqueness of the four-block.
2. Extract the unique four-point block `A₀` from the singleton filtered family. Every other block of size at least three has size exactly three.
3. Apply the catalog classification and its coloring-transfer theorem to that family. The stronger colorability lemma uses the minimum size, linearity and maximum-block properties. It holds for all such families, so it also holds with the additional criticality and counting hypotheses.
4. Retain the target import `OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1`. Check the exact root-level term `OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H3` using the unchanged upstream checker. The final proof and the kernel audit must fit the upstream file-size and axiom limits.

The H1 and H4 cases were publicly completed by @animeinc. The H2 case has separate prior work and a W107 disposition. They are outside this assignment.
