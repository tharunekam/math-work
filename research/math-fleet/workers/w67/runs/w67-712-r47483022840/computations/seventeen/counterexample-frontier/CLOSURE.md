# Seventeen equally weighted colours lie below five ninths

Write E for ordinary triples, A for oriented pairs and H for missing triples without an outgoing fork. The strongest unresolved case in the earlier score reduction was E=404 and A=102. The signed twelve-point census gives E−H≤125 at order twelve, hence at most 162, 206, 257, 316 and 383 at orders thirteen through seventeen. The separate sixteen-point certificate excludes E333/A90. These two finite premises suffice to close the seventeen-point case.

With E404/A102, H≥21 by the last signed cap. The outdegrees sum to 102. Each directed fork has a unique source, so the sum of the binomial outdegree contributions plus 404+H is 680. The minimum fork count is 17·15=255, attained only when each outdegree is six. Consequently H=21 and every outdegree is six.

At a vertex i, let b be its blank-pair degree and h its incident hole count. Its indegree is 10−b. Its ordinary degree p is 120−15−5(10−b)−h=55+5b−h. Its deletion therefore has 334−g ordinary triples, 86+b arcs and 21−h holes, where g=p−70. The sixteen-point ordinary maximum is 335 and every 335-edge graph supports at most 85 arcs. Since the deletion has at least 86 arcs, g≥0. The signed bound at sixteen gives h≤3+g. If b=4 and g=1, the deletion has E333/A90, which has been excluded.

These integer conditions imply h+9≤3b. Indeed, g+h+15=5b forces b≥3. For b=3, h=0. For b=4, h≤4 and equality would give g=1. For b=5, the signed bound gives 2h≤13. For b≥6 it gives 2h≤5b−12≤6b−18. Summing over the seventeen vertices yields 63+153≤3·68, which is impossible. Here 63 counts the three endpoints of each hole, and 68 counts both endpoints of each of the 34 blank pairs.

The signed prerequisites are finite native enumerations; the final integer implication is in FleetHelpers.SeventeenHoleCount.impossible. Together with the earlier reductions and the 906 witness, the seventeen-colour uniform score therefore belongs to [906,909]. Its density is at most 2727/4913, strictly below 5/9. The theorem about all finite hypergraphs and their limiting density is still open.
