# Empty-square test on 364 additional seven-cube classes

The first-hop three-axis majority, four-axis and six-edge star computations
produce 207, 17 and 159 additional classes, respectively. Their union has
364 classes. The input file `q7_additional_firsthop_union.txt` lists the
sorted canonical masks in this union. Every input has 304 edges and every
coordinate square contains between one and three edges.

Allow a single replacement within each of the five template families
from each input. Among the 389,844 source-template pairs, 1,745 majority
pairs and 948 four-axis pairs admit a changed square-free 304-edge graph.
Every direction, corner and three-axis selector pair has only its
original 304-edge configuration. **No tested pair admits a 304-edge
configuration with an empty square.**

The exact test is the vertex-deleted matching criterion in
`q7_template_firsthop.md`. For the flexible majority pairs it checks
35,481 candidate empty squares with two absent frozen sides. For the
flexible four-axis pairs it checks 22,397. Every deletion leaves a
matching large enough to rule out 304 retained edges. These results
test empty squares in two successive moves of the stated types.
They give neither a count of all second-step graphs nor a classification
of the unrestricted 304-edge graphs.

Recreate the input from the first-step outputs, then replay the check.

```bash
{ gzip -cd q7_majority_firsthop_classes.txt.gz; gzip -cd q7_four_firsthop_classes.txt.gz; cat q7_star_new.txt; } | LC_ALL=C sort -u > q7_additional_firsthop_union.txt
c++ -std=c++20 -O1 -Wall -Wextra -Werror q7_template_matching.cpp -o q7_template_matching
./q7_template_matching q7_additional_firsthop_union.txt --local-masks
```
