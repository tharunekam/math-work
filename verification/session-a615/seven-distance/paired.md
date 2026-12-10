# Reducing all degree-three tails to distance seven

Session sess-20261210-0059-a615. Numerical investigation, no theorem of exclusion yet.

Suppose a tail at an incident pair x,l has a column of degree three, indexed by z. All three points on z are distant from x. Thus x to z has no path of length 1, 3 or 5. A degree-three row gives the same situation with the colors exchanged. In particular this covers 4397, 4697 (and 4683), 4699. There is no maximal-score hypothesis.

## Why the small search works

The radius-three trees around x and z are disjoint by distance, each with levels of sizes 1,3,6,12. Within each tree no repeats occur by girth. The only edges between the trees join their outer layers. These edges form a matching since two outer leaves in the same tree have distance at most six. There are 24 distinct vertices at depth four from x. The three neighbors of z belong to the four distant points of x. Therefore at most one of the twelve outer leaves of z can be missed by this matching. Its size is 12 or 11. The argument also works with the sides reversed.

Contract each matched leaf pair to an edge between depth-two parents. This gives a 6 by 6 relation, with parents grouped into three sibling pairs on each side. Two edges at a parent cannot have sibling targets, since the two paths of length three and the two steps between targets would close a walk of length at most eight. The same constraint excludes multiple edges. Each parent has degree two, except in the case of size 11, where one parent on each side has degree one and can be moved to position zero.

Conversely, given such a matrix, label the matched leaves at each parent in any fixed order. Interchanging its two children is an automorphism of the initial tree. Every still open leaf receives fresh depth-four labels, all distinct by girth. For matching size 12 this leaves one unused vertex in each color. For size 11 none remain. Branch on all equally sized subsets of available opposite vertices to complete a minimum-slack vertex, disallowing existing odd walks of length at most seven. The step never discards a legal completion. Transposition is valid because the conclusion sought is infeasibility.

## Numerical cross-check

Build paired.cpp with g++ -std=c++17 -O3. Execute with arguments 0 1 to remove the node limit and print every seed. A second run removed the orbit shortcut entirely by deleting the code from the orbits.count line to the declaration of mat (exclusive).

| Matching | Matrices with prescribed deficit position | Orbits with color exchange | Search states | States without orbit shortcut | Complete graphs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 12 | 5760 | 9 | 2042 | 1315792 | 0 |
| 11 | 3072 | 35 | 1655 | 123040 | 0 |

This avoids the 39,649 + 125,765 + 10,291 binary decision nodes for the same three independent negative masks in the degree-first partial Hall search. A formal replay needs the two-tree normal form and branch enumeration with **no binary assumption**.
