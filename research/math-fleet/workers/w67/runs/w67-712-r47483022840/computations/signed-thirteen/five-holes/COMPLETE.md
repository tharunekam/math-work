# Exclusion of the five-hole equality case

There is no admissible thirteen-point template with 166 ordinary triples and five holes. The signed score 161 at H=5 leads to the previously published 9,151 canonical marked incidence types. The exact interval pruning and 44 integer certificates reduce them to the 48 marked records in `deletion-transfers/canonical-48.json`. All indices here refer to the zero-based stable ordering of that enumeration.

Among those 48 records, 44 have a signed-degree-37 vertex incident to at least two holes, or a signed-degree-38 vertex incident to at least four. The file `complete-reduced-roster.json` specifies a deletion in each case. The resulting twelve-point ordinary count exceeds the upper bound at its surviving hole count. The caps for exactly 0, 1, 2 and 3 holes needed here are 122, 123, 125 and 126. The order-zero cap follows from the previous eleven-point zero-hole upper bound of 92 and deletion averaging. The one-hole and three-hole improvements use the two independent E94/H1 exclusions in `../../signed-twelve/marked94-hole/` and `../../signed-twelve/high94-hole/`; the three-hole disjoint case uses the complete row enumeration in `../../signed-twelve/disjoint-three-hole-cuts/`. The two-hole cap follows from the E126/H2 exclusion.

The four other records have independent terminal witnesses of infeasibility.

| Canonical index | Certificate |
| --- | --- |
| 7211 | A regular deletion leaves E128/H4 with four disjoint holes. The exact directed enumeration and incoming-signature argument are in `../../signed-twelve/four-hole-perfect-matching/`. |
| 7758 | Thirty-two integer-multiplied necessary inequalities give a box gap of 137316. |
| 8847 | Integer propagation on five vertices gives pair sum at least 65 and at most 64. |
| 8952 | Seventeen integer-multiplied necessary inequalities give a box gap of 230271. |

The last three certificates and independent column and coefficient reconstructions are in `terminal-row-certificates/`. The exact box tests use integers. The original Erdős problem and the complete Lean formalization of this finite branch remain open.
