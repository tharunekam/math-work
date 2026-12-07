# Full exclusion of regular cyclic marked packings at equality

Suppose the nonpivot weight-square bound 288 is attained in a regular ternary ambient model with a weight-12 pivot z. Then its remaining positive support consists of 32 marks of weight three. They must support 72 quadrangles in a linear four-uniform incidence system. No such system with a regular cyclic action on its 32 marks can occur. The proof permits every possible projective realization of the abstract block system.

The [cyclic classification and rank certificates](../REGULAR-CYCLIC-32.md) reduce 256 different translation-invariant block systems on the fixed labelled cyclic group to 16 classes modulo odd multipliers. Direct span generation excludes 144 systems. Gluing rank-six spans along two common disjoint original host planes excludes another 32. The following independent hyperplane test excludes the remaining 80 systems in classes 1, 7, 8, 12 and 14.

Fix nonzero vector representatives of the pivot and the 32 positive shorts in F₃⁷. A hyperplane missing z is represented uniquely by a linear functional f with f(z)=1. There are 729 such functionals. Its set X of positive marks is the zero set of f on the 32 representatives. Each mark belongs to 243 sets X, counting the hyperplanes with multiplicity. Each pair belongs to 81, because the pivot and the two shorts are independent by the ambient short-cap condition.

Write n=|X| and p for the number of entire nonpivot hosts in the hyperplane. The hyperplane contains 364 projective points. Their ambient selected-plane degrees total 364+9n, since each positive has excess 9 and the pivot is absent. Counting through the 109 selected planes instead gives 4·109+9p. Any selected plane not contained meets the hyperplane in a ternary line of four points; a contained plane contributes thirteen. Therefore **n=8+p**. Every three points of an original quadrangle span its plane, so X cannot intersect a block in precisely three points. A contained block contributes four positive occurrences. Every other block contributes at most two. Each of the n positive marks occurs in nine nonpivot blocks, and consequently 9n≤4p+2(72−p). Substituting p=n−8 gives **8≤n≤18**.

Counting ordered pairs of marks in all 729 hyperplanes now forces
[
 sum_H (n_H-8)(n_H-13)
 =32cdot243+32cdot31cdot81-21cdot32cdot243+104cdot729=648.
]
Only n≥14 can contribute positively. There are two independent enumerations of the permissible subsets X. The [first](enumerate.cpp) branches on inclusion and propagates the three-of-four closure rule in both directions. The [second](independent-halves.cpp) bisects the labels into 16 even and 16 odd positions. It checks every even mask up to even translation, removes odd masks giving any three-point block intersection, and tests n=8+p. The even-mask orbit size restores all labelled counts.

| Class | Possible sets of size 14 | Possible sets of size 15 through 18 | Upper bound on the moment |
|---|---:|---:|---:|
| 1 | 16 | 0 | 384 |
| 7, 8, 12, 14 | 0 | 0 | 0 |

A single set X can occur for several hyperplanes. For n≥14 it contains at least six entire original hosts. Any two of them are distinct rank-three vector spaces meeting in rank at most one, so their span has rank at least five. At most four projective hyperplanes of F₃⁷ contain that span. Thus each of the 16 possible sets of size fourteen in class 1 contributes at most four times 6, giving 384. All five upper bounds contradict 648. This finishes the cyclic exclusion without any projective symmetry assumption. Arbitrary noncyclic block systems and the original theorem remain open.

Run `python replay.py ../regular-cyclic-32-certificates.json` from this directory to rebuild both independent enumerators, verify the exact pinned 256-system classification, and reproduce the table of all admissible sizes for each residual class. [Full replay receipt](independent-census.log)
