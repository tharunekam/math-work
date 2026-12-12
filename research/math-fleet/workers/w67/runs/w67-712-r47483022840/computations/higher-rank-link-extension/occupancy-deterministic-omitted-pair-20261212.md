# Exact deterministic repair counts in the q=k+2 distinct-label fibre model

Scope: lower construction, not global optimality or a solution of Erdos712.erdos_712. Follow-up to the exact random-clock omitted-pair repair theorem. Initially mark every repeated-label r-child missing, covering every repeated parent. Fix q=k+2, and mark a family C of distinct-label r-subsets missing as well. Each distinct parent omits a pair of labels; it is covered iff at least one C_i avoids that pair. Equivalently the transversal number of C is at least 3. In the equal-fibre model a repair family of t distinct children gives density r! (choose(q,r)-t)/q^r exactly.

## Exact three/four repair thresholds

At most two nonempty sets always admit a transversal of size at most two, so t>=3. Three sets have transversal number at least three iff they are pairwise disjoint: an intersection gives a point hitting two, then one point hits the third. Conversely disjoint sets need three points. Thus t=3 is feasible iff q>=3r.

For four sets C_1,...,C_4 with transversal number >=3, every label belongs to at most two sets (a label belonging to three or four, together with one point from the remaining set if necessary, is a two-point transversal). Encode labels of double membership by their two-element supports on [4]. No two realized double supports can be disjoint, since their two labels would hit all four sets. Every pairwise-intersecting family of edges of K4 is contained in a star or a triangle: if two distinct edges are ab and ac, an edge not containing a must be bc; once bc occurs every edge is among ab,ac,bc. The empty family is contained in a star.

Write D for the count of double labels, with multiplicity. In the star case all D belong to one set, so D<=r. In the triangle case each double label counts twice among the three triangle sets, so 2D<=3r. Therefore the union has size 4r-D >= ceil(5r/2), including the star case. Necessity follows.

Sufficiency: let a=floor(r/2). Take disjoint groups A,B,C of sizes r-a,a,a, and a further group S of size r-2a. Use C1=A union B, C2=A union C, C3=B union C union S, and C4 a disjoint group of size r. The union has size 3r-a=ceil(5r/2). The first three sets have no common point; any transversal of all four must hit C4 separately and at least two of the triangle sets separately. All four have size r and the family has transversal number >=3. Extra labels may be unused. This proves the exact minimum t=4 when ceil(5r/2)<=q<3r and t>=5 below that threshold. Together the two exact cases give a constructive all-rank lower bound d(q-2,r)>=r! (choose(q,r)-t)/q^r on the stated ranges. Exactness refers only to this equal-fibre model with all repeated children missing.

## Strict comparison with the shared-clock model

Every shared-clock realization gives a feasible repair family and hence at least t repairs. Lexicographic ordering of all r-subsets is an order of positive probability under independent continuous uniform clocks. For each omitted pair inside the first r+2 labels, the lexicographically first r-child of the parent is exactly the other r labels of that prefix. These choose(r+2,2) distinct chosen children exceed four for r>2. Thus the expected repair count strictly exceeds t whenever t is 3 or 4. The deterministic optimum strictly improves the earlier exact shared-clock bound throughout these ranges. No claim against the optimized full-partition catalogue.

## Replay

The accompanying JS independently enumerates all 64 possible double-support families, verifies star/triangle classification, explicitly constructs every witness for ranks 3..40 and q=ceil(5r/2)..3r+3 and checks every omitted pair. It compares all applicable rows from the previous exact rational receipt with the new deterministic bound using BigInt. The predecessor input is occupancy-exact-omitted-pair-repair-20261211-receipt.json. No Lean formalization of this theorem yet.
