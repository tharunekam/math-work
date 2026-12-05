# Formal direction-design obstructions

The four standalone sources use Lean's standard library and each includes
a printed axiom audit. Each source was checked separately with warnings
treated as errors by Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
The receipts identify the exact command, source SHA-256, verified official
release SHA-256, stdout, stderr and exit status. All four exit statuses are
zero. No custom axioms, admitted arguments or proof placeholders occur.

* Cyclic66.lean excludes two six-point lists whose ordered differences
  cover precisely the nonmultiples of eleven modulo 66 and the twelve
  diagonal zeros. This is the relative difference family required for a
  regular cyclic direction design, as explained in order-eleven/README.md.
* Cyclic11Six.lean proves that the residual moment equations for a pair of
  fibres are incompatible after deleting six common transversal block
  orbits.
* Cyclic11Two.lean proves the forced third transversal if, after deleting
  two such orbits, one fibre has a single remaining singleton and all its
  other entries are zero or two.
* DihedralParallel.lean derives the exact inventory of reflection-fixed
  blocks from the coverage of fixed and transposed pairs. It establishes
  the counting step leading to the D22 Cayley graph classification.

These are necessary-condition theorems for directions of a putative
133-point space. They do not assert a solution of the ambient problem.
