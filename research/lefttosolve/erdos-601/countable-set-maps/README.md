# Countable set mappings on a well-order

Let each vertex of a well-order have a countable list of directed neighbors. Incoming degree is unrestricted. `OrdinalRay.color_enumerated_map` constructs a proper coloring for every directed edge between distinct vertices. Its colors are pairs consisting of a member of a palette and a finite word of natural numbers. The palette must have a point outside the range of every sequence of its members. An uncountable palette has this property. In particular, one may take a palette of size ℵ₁, and the product with the countable set of finite words still has size ℵ₁.

For a starting vertex, its forward closure consists of the endpoints of all finite index words. Label each vertex by the least start that reaches it and choose a witnessing word. Along a directed edge the least start can only decrease. Edges between distinct least starts are separated by well-founded recursion, since a vertex has only countably many outgoing constraints. Distinct vertices that share their least start require different witnessing words. The pair of labels therefore separates every required edge.

`OrdinalRay.boolean_coloring_of_countable_edges` supplies an explicit palette of Boolean sequences using Cantor diagonalization. `OrdinalRay.large_free_class_of_enumerated_map` turns a pigeonhole theorem for the chosen palette into a free set. Its size assumption appears explicitly in the statement. Two product lemmas explain how a free family of levels can be distributed among rows without creating an edge inside a selected level.

This is a graph-coloring ingredient in work on Erdős 601. The formal statement and axiom log for each of the fourteen declarations are included. The kernel check uses Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with core library imports only. Run `python3 check.py --output /tmp/ordinal-coloring-check` from this directory. The checker rebuilds the modules in a fresh temporary directory.

## Free subrows at singular cardinals

`OrdinalRay.diagonal_free_rows` formalizes the row-selection step of Hajnal's free-set argument. Suppose each row is internally free and every cross-row edge points to an earlier row. The cutoff order must bound countable sequences and families indexed by the rows. Each row must admit a full monochromatic subrow split into disjoint full copies indexed by the cutoff order. Under these hypotheses a single selection retains an injection from every row and avoids all directed edges between different selected vertices.

The proof uses the fact that one enumerated neighbor can hit only one earlier column. All columns hit from a vertex therefore have a common strict upper bound. Thin each row to make that bound constant, and select one column above all row cutoffs. [Hajnal's original paper](https://doi.org/10.4064/fm-50-2-123-128). [Theorem 9.3 and the singular case](https://www.math.cmu.edu/~rami/MOAB1.pdf#page=772).

The current [six-module source](https://github.com/tharunekam/math-work/commit/cbdd11f4b3c531c0f45eddaad3c7cb9e4766f8f6) and [native compiler receipts](https://github.com/tharunekam/math-work/commit/f6d5bea1288c07e10615daf9017e0441fadcb066) are preserved on the worker branch.
