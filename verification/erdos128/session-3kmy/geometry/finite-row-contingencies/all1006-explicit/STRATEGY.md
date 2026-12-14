# Optional explicit-composition generator

This is an inert second generator. The original 877,719-byte candidate and its
generator remain untouched. No expanded Lean candidate has been written here,
and no compiler, kernel, ref update, or workflow activation was performed.

The row data and all 1,006 archive-equality/column-membership declaration blocks
remain byte-identical to version 1. The layout is still 68 blocks of at most 16
rows, grouped into the same 11 original chunks. All 10,060 column witnesses and
the original assignment order are preserved.

The optional change makes proof composition explicit:

- Each block rewrites its own literal row/key definitions without automatic
  closing, starts with a fully typed empty-tail certificate, and adds rows using
  every structural parameter of `linked_cons_of_members_3kmy` explicitly.
- Each chunk rewrites its two routing/key identities, then joins typed suffix
  certificates with fully explicit `xs`, `ys`, `ks`, and `ls` parameters.
- The final `linked` proof uses the same explicit append construction. Its exact
  original statement is preserved, as are the entire `heavy_mesh` declaration and
  body, `topSpan`, `topDen`, `topNum`, imports, options, and original assignments.

There are 1,006 explicit cons applications, 67 explicit append applications, and
1,153 local tail certificates across the complete file. New internal block-key
definitions use list literals; original chunk-key and assignment definitions
remain unchanged. No module or premise is added.

Pure text generation projects **1,741,481 Lean bytes**, an increase of 863,762
bytes. The repeated literal suffixes are bounded by the fixed block size of 16.
This trades more proof text for fully determined composition parameters. It is
not a measured memory improvement or a Lean acceptance claim.

`generator.patch` shows the complete change from version 1. The new generator
retains immutable source411 input bindings and adds preservation checks allowing
only the `linked` proof body to change within its former suffix. The following
`heavy_mesh` endpoint must remain byte-identical. `generator-review.json` records
the exact files, counts, source comparisons, and limits of the local checks.

Selection remains contingent on the exact-prefix diagnostic and the complete
conditional prototype result. The accepted four-row prefix gives no acceptance
to this unexecuted 1,006-row generator.
