# Ordinary review: SidonTripleIncidence.lean

**Verdict:** the exact helper statements and the supplied mathematical arguments are sound. This is an ordinary source review, not a Lean kernel check. No compiler was invoked and no axiom-closure result is claimed.

Reviewed source SHA-256: `73a8dbc9f0761657079129c71771e7bc67cee7d076cf3cdcbf1991fa9ba01976`.

The imported Sidon definition was compared with the pinned Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and matches that checkout's HEAD. Its four argument names are `i₁, j₁, i₂, j₂`; the tested sum equality is `i₁ + i₂ = j₁ + j₂`.

## Equal positive differences

For endpoints `x,x+d,y,y+d` in a Sidon set, the equation `x+(y+d)=y+(x+d)` gives either `x=y`, or `x=x+d`. The latter contradicts `d>0`. The order of arguments in the submitted Lean source is correct for the pinned definition.

## Gluing and associativity

In `left_gluing`, the two triples share an edge of length `u+v`. The assumption `0<u+v` allows the equal-start lemma to align their starting points, giving the four listed positions. In `right_gluing`, the second edge of the first triple and the outer edge of the second triple have length `v+w`. Positivity forces the latter triple to start at `a+u`. The reverse directions merely select the appropriate positions from a quadruple. The final iff is the composition of these two equivalences.

The `triple_start_unique` lemma is also correct: it requires only the two outer endpoints and positive total span, not the middle points.

## Scope

The stated assumptions permit individual zero gaps. The proof remains valid, but `Quadruple` then means four listed positions, possibly repeated; it does not assert four distinct marks. Finiteness of the set is unnecessary. These identities do not imply any new upper bound on the size of a Sidon set, any estimate for `h(N)`, or an improvement to the error exponent.

This review is deliberately separate from the finite constructed-model experiments and their result files.

## Import-only revision

The sole source change from the prior reviewed bytes is `import Mathlib.Tactic` becoming `import Lean.Elab.Tactic.Omega`. Reversing exactly that line reproduces the prior source SHA-256 `4ad8b547a2ad23678b5f47653240eaca84a9cb3b8ee5a881909e023e51add53f`. All definitions, theorem statements, and proof bodies are unchanged, so the ordinary mathematical verdict is unchanged. This review did not compile either version; hosted verification remains separate.

## Explicit arithmetic revision

The newest revision removes the explicit tactic import and makes the following proof replacements:

- Replaced omega sum-equality proof by associativity/commutativity simp.
- Replaced omega contradiction by x<x+d from d>0, then inequality against x=x+d.

These are mathematically correct. Reversing exactly these changes reproduces prior source SHA-256 `be2c041ff1dec18e558c879fff278c77a3007ca9ea5ee03f10a72ae3fb98696f`. All definitions and theorem statements are unchanged; no additional source difference was present. This reviewer did not compile the source.
