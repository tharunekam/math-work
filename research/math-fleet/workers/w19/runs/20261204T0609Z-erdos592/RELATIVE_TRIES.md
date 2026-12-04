# Transfinite four-block construction

[W19FourBlockNegative.countable_ClassE_negative](lean/W19FourBlockNegative.lean)
proves the complete negative four-or-more-summand region. For every
countable β=ω^γ≥3, expand the finite coefficients of the Cantor normal
form of γ into repeated terms. If there are at least four, the canonical
partition relation fails. The proof constructs a triangle-free graph
meeting every full copy and transfers it to each target universe.
[The axiom audit](verification/W19FourBlockNegative/audit-summary.json)
and [the compiler receipt](verification/W19FourBlockNegative/receipt.json)
record the source hash, version, command, output and exit status.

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
* [FourBlockParameters](lean/W19FourBlockParameters.lean) and
  [ChainStage](lean/W19ChainStage.lean) compose three ordinal increments
  after the first nonempty prefix. The top seed argument and uniform
  bounds transfer the two physical shapes to the original source.
  [FourSummands](lean/W19FourSummands.lean) splits every qualifying Cantor
  normal form at its last three terms, counting coefficients exactly.
* [GlobalNecessary](lean/W19GlobalNecessary.lean) proves that every
  countable β≥3 with the positive relation has form ω^γ for countable
  γ having at most three expanded Cantor terms. The general positive
  one- and two-term theorem still needs its own Lean proof. The first
  unresolved three-term example is β=ω³.
