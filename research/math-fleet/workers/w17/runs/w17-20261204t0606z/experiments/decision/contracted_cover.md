# Explicit sparse-half gap on the balanced nine-vertex core

At a putative 12-support equality witness, edge augmentation and folding force a 2x2 cell matrix with weights u,1/5-u,1/5-u,u. Write x0,x1 and y0,y1 for the endpoints of the two disjoint edges outside that matrix, and h for the hub. Their five weights total 3/5. All independent sets have weight at most 2/5. Let delta be the minimum mass deleted to make the remaining support homomorphic to C5.

For this entire real-weight family, including zero-weight vertices, the exact interval verifier establishes the following sufficient inequalities for the minimum ordered edge energy b of a bounded half.

delta >= 1/100 gives b <= 3999/100000
delta >= 2/100 gives b <= 3990/100000
delta >= 4/100 gives b <= 3900/100000
delta >= 10/100 gives b <= 3850/100000

The compact indices 0,...,8 correspond to old indices [1,2,4,7,8,10,11,12,14]. The verifier enumerates graph homomorphisms into C5 on all 512 subsets. The inclusion-maximal C5-homomorphic compact masks are 255,319,351,381,382,415,445,446,477,478,495,503,507,508. These 14 are obtained on the core itself. An earlier literal-cycle twin-pattern list suggested 12 subsets and did not capture arbitrary homomorphisms.

A row interchange, column interchange or transposition preserves the graph. By first sending a heaviest outer-pair endpoint to x0, then interchanging the columns if needed, one can impose x0 >= x1,y0,y1 and u >= 1/10 simultaneously. Every outer endpoint has weight at most 1/5 because it is independent with the opposite row or column of mass 1/5. The hub has weight at most 2/5. This gives the initial six-coordinate box. All variables are real numbers scaled by D=163840. The code encodes total mass, independent-set inequalities, and the fourteen deletion lower bounds as affine inequalities. Interval tightening rounds outward and discards a box only when a lower bound on one of those affine forms is positive.

For an accepted box the verifier takes the nine individual lower bounds c_v on vertex capacities there. It exhibits a subset I and pivot p outside I with 0 <= D/2-sum_I c <= c_p. Its fixed vector takes c_v on I, the residual on p, zero otherwise. That vector is feasible for all real weightings in the entire box. Its exact ordered energy is 2 times the sum of edge products inside I, plus 2 times the residual times the mass of the pivot's neighbors in I. The comparison uses integer arithmetic. A branch bounds a real interval by two overlapping closed halves covering it. The recursion accepts only if both children accept. The denominator controls box resolution and is not a restriction to rational input weightings.

Replay:
g++ -std=c++17 -O3 -Wall -Wextra contracted_cover.cpp -o contracted_cover
./contracted_cover 1 3999 2000000
D 163840 min C5 deletion 1/100 bound 3999/100000 nodes 8117 feasible leaves 3578 infeasible leaves 481 unresolved 0 certified 1
./contracted_cover 2 3990 2000000
D 163840 min C5 deletion 2/100 bound 3990/100000 nodes 4685 feasible leaves 2015 infeasible leaves 328 unresolved 0 certified 1
./contracted_cover 4 3900 2000000
D 163840 min C5 deletion 4/100 bound 3900/100000 nodes 3629 feasible leaves 1542 infeasible leaves 273 unresolved 0 certified 1
./contracted_cover 10 3850 2000000
D 163840 min C5 deletion 10/100 bound 3850/100000 nodes 351 feasible leaves 168 infeasible leaves 8 unresolved 0 certified 1

This is a standalone finite integer computation with a mathematical justification, not a Lean kernel receipt. The unqualified delta=0 call does not certify all weights at this resolution. This does not solve the full 16-vertex target.
