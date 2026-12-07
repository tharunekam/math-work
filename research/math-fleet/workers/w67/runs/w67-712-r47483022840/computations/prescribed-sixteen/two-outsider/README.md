# A 334-edge extension cannot have a 220-edge two-root deletion

Take a tetrahedron-free triple system on 16 vertices with 334 edges and a distinguished pair of codegree 12. Write W for the 12 common neighbours and u,v for the two outsiders. Let q be the number of triples left on deleting the distinguished pair. Deleting one vertex of W produces a 15-vertex pair of codegree 11 with at most 272 edges. Deleting an outsider leaves codegree 12 with at most 269 edges. The twelve W degrees are therefore at least 62 and the two outsider degrees at least 65. The sum of these fourteen degrees is 2·334+q−12. Their total excess over those lower bounds is q−218. As the ordinary maximum on 14 vertices is 220, only q=218,219,220 need consideration.

For q=220 the complete supplied catalogue contains 286 ordinary types. Fix one type, an unordered choice of u,v and the number C of roots adjacent to the pair uv. Interchanging the roots when C=1 permits fixing which root sees uv. The two outsider degree excesses have sum at most q−218. If pᵢ is the degree in the old 14-vertex family, the required numbers of root spokes at u,v are bᵤ=65−pᵤ−C+tᵤ and the corresponding expression at v. Each pair inside W occurs in at most one root link, since both of its vertices share the distinguished pair. The number of unused W pairs is h=q+bᵤ+bᵥ+C−256.

For each vertex i of W, enumerate its four-bit spoke pattern. If sᵢ spokes are present, the number of incident unused W pairs plus the degree excess at i is pᵢ+sᵢ−50. An old triple {u,v,i} rules out a pair of same-root spokes at any root seeing uv. For a W pair {i,j} a root colour is forbidden when some old triple {i,j,z}, z in {u,v}, has both spokes of that colour. If both colours are forbidden the pair uses a hole. Propagation retains every possible spoke assignment: it uses lower and upper bounds on each spoke sum, on the number of forced incident holes, and on their total. Remaining non-singleton masks are branched exhaustively. No q=220 assignment even reached a complete spoke pattern.

The source also implements the final W-pair colouring constraints and independently accepts the recorded 332-edge physical witness with the same marked codegree. The driver exits with code two if it reaches a search limit. The supplied run completed every branch. The q=218 and q=219 cases are outside this receipt; the finite result and its code are research towards Erdős 712.

From the run directory, use Node:
```sh
node computations/prescribed-sixteen/two-outsider/verify.cjs computations/uniform-eighteen/order14-absolute-holes/ordinary220.txt computations/prescribed-sixteen/witnesses.json
```

The roster is pinned as Git blob 57cf51797ba3bd9ac1fa52c32d5a7ede36f44766. The 15-vertex marked bounds are in computations/prescribed-fourteen-fifteen. The raw bits use lexicographic triples in vertex order.
