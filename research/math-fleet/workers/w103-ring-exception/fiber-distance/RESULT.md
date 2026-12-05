# Distance from an additive matching template

FiberDistance.uncovered is a theorem about arbitrary quadrilateral-free simple graphs on Fin n. Across all orders of arbitrarily high even-degree Erdős 552 bands, take an injectively placed pattern of full additive fibers and retain at least k target classes in every row. Give each row an arbitrary endomorphism of the finite abelian group, arbitrary column labels and independent row and column translations. Some row then has at least ceil((k−3(a+2c+5))/4) distinct retained class cells whose prescribed perfect matching loses an edge.

Here a and b are the fixed offsets in the bounds (k+1−a)q ≤ n ≤ (q+b)², and c locates the degree band (k+c+1)² ≤ n < (k+c+3)². A class cell is counted once when any one of its matching edges is absent from the ambient graph. The graph may have arbitrary additional edges and vertices outside the embedded pattern.

EditedRows.uncovered permits whole matching cells to change adversarially. EditedGraph.uncovered permits any ambient adjacency relation containing every uncorrupted matching. EditedFour.uncovered lifts the repeated neighbors to a literal cycle on four distinct vertices in a simple graph on Fin n. FiberDistance.uncovered takes the contrapositive and chooses the largest admissible integer error budget. The theorem concerns proximity to the specified patterns.

The portable receipt independently builds all 30 SHA-bound Lean sources and freshly imports all 73 recorded declarations on Lean 4.33.1. Each direct compilation and fresh import is free of warnings and reports only the standard Lean axioms. Run python reproduce.py to reproduce the build.
