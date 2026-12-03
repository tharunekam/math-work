# Ordinary review: TensorSidon.lean

**Verdict:** the exact displayed statements and their supplied arguments are mathematically sound. This is ordinary mathematical/source review only: no compiler or axiom-closure check was performed.

Reviewed source SHA-256: `704a36021319b2ed2150950a481140f39fb8a54fcb2b2b71528523a4bcc72907`.

## Tagged common-neighbor injection

For distinct rows `x,x'`, equality of `tag(x,y)-tag(x',y)` and `tag(x,z)-tag(x',z)` gives equality of the two cross-paired tagged sums. The first alternative of the pinned Sidon definition equates `x` and `x'`, contradicting the hypothesis. The other alternative equates `y` and `z`. The source uses the pinned `i1,j1,i2,j2` argument order correctly. Its transposed common-row proof is equally valid.

Only commutativity of coordinate addition is used in `G,K`; the stated additive commutative monoid assumptions suffice. Subtraction occurs only in the additive commutative group `H`.

The finite common-column and full-grid cardinality bounds use explicit injections into `H`. The hypotheses providing two distinct rows or columns are present where needed. The maximum-of-two-factor bounds correctly combine the two one-sided results.

## Untagged criterion

A complete nondegenerate rectangle gives the equal sums `(x,y)+(x',y')=(x,y')+(x',y)`, so a Sidon subset must be rectangle-free.

Conversely, inside a product of two Sidon sets, a repeated sum yields one of two pairings in each coordinate. If those pairings agree, the desired Sidon conclusion is immediate. If they disagree, the four occupied cells form a rectangle. Rectangle-freeness forces equality of its rows or columns, restoring an aligned pairing. The source covers all four cases and its coordinate equality chains have the correct directions.

## Scope

The tagged set has one prescribed tag over each occupied cell. The tagged injection/cardinality results do not need Sidon hypotheses on the coordinate factors; the untagged iff does need both factors to be Sidon.

The current source proves the injections, full finite/product cardinality restrictions, and the untagged rectangle criterion. It does **not** yet contain the separate dense-edge double-counting inequality `m^2/b-m <= r*a*(a-1)` discussed in the ordinary research note. It also does not prove an asymptotic Sidon bound, a lower construction for Erdős 30, or an obstruction to arbitrary interval constructions. Transfers involving integer encodings or carries would need their own hypotheses and arguments.

The reviewed source is identified by hash above; later edits require a corresponding update to this review.

## Import-only revision

The sole source change from the prior reviewed bytes is `import Mathlib.Tactic` becoming `import Lean.Elab.Tactic.Omega`. Reversing exactly that line reproduces the prior source SHA-256 `1d7476c2ff9c938f889239c3ad46978e975453861dd075f150fea87b8d4ede3b`. All definitions, theorem statements, and proof bodies are unchanged, so the ordinary mathematical verdict is unchanged. This review did not compile either version; hosted verification remains separate.

## Explicit arithmetic revision

The newest revision removes the explicit tactic import and makes the following proof replacements:

- Replaced two omega proofs of 1<card from 2<=card by Nat.lt_of_succ_le.

These are mathematically correct. Reversing exactly these changes reproduces prior source SHA-256 `217b29b557ff999dc80a9dc39fde859f348d3a5be387120a51fbedc73928e8d6`. All definitions and theorem statements are unchanged; no additional source difference was present. This reviewer did not compile the source.
