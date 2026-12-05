# Exact minimum number of added far incidences at signed radius four

Use the actual marked left and right predecessor moves and the candidate far-left incidences of optimal-signed-sphere-transport.md. At d=4 the target ratio is 8/5. The least number of *individual* far incidences needed in addition to all near ones is as follows.

| level | required incidences | number of minimum choices |
| --- | ---: | ---: |
| n=2,…,7 | 0 | 1 |
| n=8 | 1 | 2 |
| n≥9 or integral | 4 | 1 |

At every d≥5 the preceding all-level theorem uses at most two individual far incidences; both are necessary in the integral group at every such radius. Thus the single four-incidence exception is exact, for all principal moduli, in the first radius of the optimal whole-sphere theorem.

In the integral radius-four diagram there are 32 children, 20 parents, 92 distinct ordinary arcs and 14 additional candidate far arcs. The required four, written child → parent, are

    [-1,1;1,-2] → [-1,1;0,-1],
    [-1,0;2,-1] → [-1,0;1,-1],
    [-1,-1;-1,-2] → [-1,-1;0,-1],
    [-1,0;-2,-1] → [-1,0;-1,-1].

All four together give integral maximum flow 160 with demands 5 and capacities 8. Each is indispensable even if *all thirteen* other far candidates are supplied. Deleting the first or third leaves a cut with 31 children and 19 parents (155>152). Deleting the second or fourth leaves a cut with 29 children and 18 parents (145>144). For example after deleting the second the three omitted children are [-1,2;0,-1], [-1,1;1,-2], [-2,1;1,-1]; their complement loses the parents [-1,1;0,-1] and [-1,0;1,-1]. The other direction follows by simultaneous sign reflection of the two translation directions.

The executable constructs exact signed matrices and directed neighborhoods. At each deficient integer maximum flow, any successful extension must add at least one arc leaving the reachable source side of its residual cut. Branch on all such unused candidates; iterative deepening returns the exact minimum and enumerates all minimum choices. The supplied finite outputs include the concrete matrices for each modulus and both the size and multiplicity of the optimum. There is no use of a continuous relaxation or heuristic minimization. For n≥12 a modular coincidence cannot create a new near or far predecessor incidence: the parent has radius 3 and the length-three conjugated move gives an integral point of radius at most 6, with entries at most H₆=7, while all children have entries at most H₄=4. A congruent difference of entries of absolute value at most 11 is zero there. The two endpoint layers themselves are unchanged for n>8. The checker handles the three boundary moduli 9,10,11 directly as well as all smaller levels.