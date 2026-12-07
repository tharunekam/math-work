# Exact local-degree restrictions for all hard mark populations

Fix eleven marked vertices inducing the Grötzsch graph in a triangle-free graph on n vertices. For each of the five legal mark-neighborhoods of weight nine, record whether its class is occupied. The five masks in cyclic order are 417, 834, 676, 360 and 720. Choose one physical vertex from each occupied class. Let d be the minimum of the degrees of the eleven marks and the chosen representatives. All remaining vertices may have arbitrary degrees.

| Occupied hard types, up to the pentagon symmetries | Optimal normalized incidence bound | Deficits of the compulsory types in the listed cyclic order |
|---|---:|---|
| None | 10/29 | — |
| One | 11/32 | 0 |
| Adjacent pair | 12/35 | 0, 0 |
| Opposite pair | 14/41 | 1, 1 |
| Three consecutive | 15/44 | 1, 0, 1 |
| Spread triple, cyclic positions 0, 1, 3 | 18/53 | 3, 3, 1 |
| Four, cyclic positions 0, 1, 2, 3 | 22/65 | 3, 3, 3, 3 |
| All five | 5/15 | 1, 1, 1, 1, 1 |

If the displayed fraction is q/t and the class sizes in the last column are b_i, then t d is at most q n minus the sum of the listed deficits times the respective b_i. In particular, if exactly four types occur and B is their total number of vertices, then **65 d ≤ 22 n − 3 B**. For all five types, **15 d ≤ 5 n − B**. At d ≥ 22 n/65, at most three hard types can occur. This conclusion uses only the listed physical vertices. For the four-type bound the coefficients on the eleven marks are (7,5,5,7,3,4,4,4,4,6,4) and on the four representatives are (4,2,2,4).

For a legal mark-neighborhood m, its contribution to the weighted sum of degrees of the marks is the sum of the coefficients of its neighboring marks. Its contribution to each representative's degree is at most that representative's coefficient when the two signatures are disjoint, and is zero otherwise, by triangle-freeness. Maximizing this score over the allowed signatures yields q. On each compulsory hard signature its smaller score yields the displayed population correction. The dual coefficients sum to t, so the degree lower bound on these physical vertices gives the inequality.

Each row is also exact as a supremum of the corresponding **incidence inequalities on class masses**. The [integer data](hard-occupancy-duals.json) give a probability distribution, in homogeneous integer coordinates, attaining q/t simultaneously as a lower bound for every mark incidence and every required disjoint-neighbor capacity. If its support omits a compulsory type, adding arbitrarily small positive mass to every such type approaches the same bound with exact occupancy. The inference to actual triangle-free graphs uses only the upper bounds.

The [independent verifier](verify-hard-occupancy-duals.mjs) rebuilds all 103 legal masks from the actual marked graph, verifies each symmetry against all eleven adjacency rows, partitions all 32 occupancy patterns, checks every dual score and compulsory deficit, and tests every individual primal incidence against the claimed bound. Run it with Node from this directory.
