# Transfinite four-block construction

The final theorem on **all** sorted four-block decompositions is not yet
being claimed here. The verified interfaces below concern the actual
representation, rank estimate, or pair construction and are reusable
separately. Check the live worker state and per-declaration audit receipts.

* [RelativeRepresentation](lean/W19RelativeRepresentation.lean) realizes
  A^r by a tree of rank bounded by r for every countable r and alphabet A
  of order type ω^a with a>0. Wide nodes preserve their actual A-label;
  natural indices at thin limit nodes add no physical letter.
  [ThinTop](lean/W19ThinTop.lean) exposes the top seed and proves that
  every sufficiently large subset has large fibers arbitrarily far out.
* [SeededHits](lean/W19SeededHits.lean) proves that two actual causal
  programs, for the two fixed shapes with independently preselected seeds,
  force adjacency in the same triangle-free graph. No assumption about
  the length, order or size of the physical word image is needed.
* [Rank bound](lean/W19RelativeBounds.lean) and
  [program extraction](lean/W19RelativeFreedom.lean) connect the order of
  true leaf subsets with a genuine program returning one of their members.
  The sharp estimate treats equality at the multiplicative boundary.
* The unrestricted graph theorem at three successor steps after any positive
  prefix already stands independently; see [SUFFIX_FAMILY.md](SUFFIX_FAMILY.md).
  Generalizing that partial result to four arbitrary sorted CNF blocks
  requires composing three budgets and verifying the exact root theorem.
