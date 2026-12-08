# Indexed set mappings on a well-order

Let each vertex of a well-order have its outgoing neighbors indexed by a type `J`. The bound applies independently at each vertex. Incoming degrees are unrestricted. The special case `J = ℕ` covers countably enumerable maps.

`OrdinalRay.enumerate_injected_successors` turns a local injection from each outgoing neighborhood into `J` into an enumeration of exactly the edges. Empty neighborhoods are allowed. For any palette `C` escaping every  `J`-indexed family, `OrdinalRay.color_indexed_map` produces a proper coloring by `C × List J`. The least starting vertex that can reach a given endpoint supplies the recursion order. A finite witness word separates distinct endpoints reached from the same start. Boolean functions on `J` give an explicit palette by diagonal complementation.

`OrdinalRay.free_class_of_local_injections` takes a pigeonhole hypothesis for this palette and returns a free subset satisfying the requested largeness predicate. The two product-selection lemmas explain how injective choices of free levels give independent images across rows.

## Singular row selection

`OrdinalRay.diagonal_indexed_free_rows` applies to a well-ordered family of internally free rows with no edges from earlier rows to later rows. The cutoff order must strictly bound both  `J`-indexed hit labels and all row cutoffs. Each row must admit disjoint full copies on which its cutoff is constant. A single column above every cutoff then retains an injection from each entire row and excludes every edge between distinct selected vertices. `OrdinalRay.free_union_of_indexed_rows` transports the selection back into the ambient graph. The natural-number specializations are preserved. [Hajnal’s paper](https://doi.org/10.4064/fm-50-2-123-128).

## Verification

From this directory run `python3 check.py --output /tmp/ordinal-coloring-check` with Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The checker rebuilds nine modules in a fresh temporary directory and audits all 28 named declarations. Five use no axioms. The other 23 use subsets of `propext`, `Classical.choice`, and `Quot.sound`. Source and stdout digests appear in `verification/receipt.json`. The full Erdős 601 classification remains open. [Worker sources and original receipts](https://github.com/tharunekam/math-work/commit/80363cccb26ee4f4025f1ac158709aef6faedaa8).
