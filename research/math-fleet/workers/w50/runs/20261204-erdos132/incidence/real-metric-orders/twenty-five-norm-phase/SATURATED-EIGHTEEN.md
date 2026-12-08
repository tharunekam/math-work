# Saturated eighteen-site grade, with equilateral triangles allowed

Let S consist of eighteen Euclidean points, with a conjugation-stable F25 place as in TRIANGULAR-CLASSIFICATION.md. Suppose eight distinct positive lengths each occur at least nineteen times and their pair differences all have the same valuation grade. This is impossible. In particular a putative eighteen-site exception with eight abundant lengths would have to distribute those lengths over at least two grades. No condition on equilateral triangles is used.

The 153 unordered pairs leave room for exactly 19 occurrences of each of the eight lengths and a single additional pair, since the diameter is always rare (at most 18 occurrences). The additional pair has diameter D. If no parent ball at the common grade contained the whole set, there would be at most C(17,2)=136 pairs within parents: merging parts increases their internal count. But the common grade has at least 152. Thus there is a single parent at this grade containing all eighteen sites. The occupied children (residue digits) are either eighteen singletons or sixteen singletons and one double. Indeed every pair internal to a child has a different grade, and there is at most one such pair.

In the singleton case each nonzero residue norm on the 18 occupied digits has degree at most six, so at most 54 unordered edges. No bank contains three abundant lengths, which require 57 edges. All four banks hence have exactly two abundant lengths. Remove one endpoint of the unique diameter. The other seventeen sites have distinct digits with at most two physical lengths in each bank. The local classification gives an actual multiplicity of at least 30 in this subset. It cannot fit within the global maximum of 19.

In the double case take one representative per occupied digit, write S0 for the 17-element support, U for its 8-element complement in F25 and b for the doubled digit. Each single-norm graph is 6-regular on 25 vertices, hence has 75 edges. Its weighted cross-edge count including the duplicate is
```
75 - 6*8 + e(U) + 6 - deg_U(b).
```
Here e(U)<=23. Otherwise the six neighbors of every one of its eight vertices would all be in U. The norm Cayley graph is connected because its six nonzero step vectors cannot all belong to one of the five-element additive lines. A nonempty proper set cannot be a union of its components. The weighted count is therefore at most 56, again too small for three abundant lengths. Every bank has exactly two. Retaining one member of the old diameter pair yields the preceding seventeen-site contradiction.

The lower bound of 30 follows from the verified physical coordinate tables in two-per-norm-hexagon.json and TRIANGULAR-CLASSIFICATION.md, or by examining all 26 normalized Euclidean examples directly. This is a conditional exclusion, with the common-grade hypothesis explicitly retained.
