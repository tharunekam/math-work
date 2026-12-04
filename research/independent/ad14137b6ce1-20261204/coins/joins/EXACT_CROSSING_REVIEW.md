# Root code review of the frozen exact crossing counter

Reviewed source: `exact_crossing.cpp`, SHA-256
`980c9bde3f740bd31a8a51480989bcc02a083a84906c8a06bf87f44b0c3edcee`,
and `disjoint_crossings.py`, SHA-256
`7f61a5ea47c8ec6e3fd59c220dd7dea69b6be9a4c50cfb46f6e787863cd1a0e4`.
The mathematical equality and unique-crossing arguments were separately
reviewed in `../algebra/EXACT_BALANCED_DUAL_AUDIT.md`.

The scalar optimum is represented by its positive and negative counts.
At fixed rational price a/d the lexicographic key is
`(a*P+(d-a)*N, P-N)`. The second component selects the smallest slope of
all price minimizers, exactly the right derivative. Affine translation
preserves this ordering. Therefore the neighboring optimum difference
and the two binary children implement the ordinary scalar recurrence
without losing derivative information.

The relative-state graph is built in breadth-first order; recorded
minimum depths make every child used within the requested horizon valid.
Absolute costs are then counted by exact nonnegative integers. Scalar
price increments are nonnegative, so dropping states above the largest
requested threshold is safe. The backward maximum remaining increment
also safely drops states that cannot reach the lowest threshold at any
reported future width; zero-bit continuation preserves the current cost.
Pruning changes no crossing count. Unpruned mode additionally checks
total mass at each width.

At price exactly d*m, the condition P>N detects a positive right slope.
The mathematical crossing result makes these events disjoint between
prices. The driver includes every possible reduced price: its denominator
is at most width+1, its numerator is at most m, and its interval exclusions
are consequences of the binary and single-terminal representations. The
rectangle-wide exclusions use the smallest budget and greatest width,
so they cannot drop a required interior row.

The frozen source limits width to 127. Its unsigned 128-bit counts cannot
overflow: every state layer has total mass at most 2^127, and all partial
sums are nonnegative. Its relative-state and count indices are in range
for the driver-generated prices used in the saved rectangles. Enlarging
the width requires different arithmetic and storage, and is being done
in separate sources rather than silently changing this certificate.

The existing replay records 767 exact matches against the independent
unpruned Pareto data and additional direct signed-digit, lattice-edge,
and crossing checks. This review concerns that finite counter and its
recorded domain. It is not a corridor or root acceptance.
