# Certified lower bounds for OEIS A350417

The standalone theorem `A350417.Lower.all_lower` proves that a legal packing
attains the listed height at every width from 1 through 61. The geometric model
allows real lower-left coordinates for axis-aligned squares. Each integer side
length is available once. Every point beneath a square must be occupied down to
the floor. At every real horizontal coordinate inside the strip, the first
listed number of rows must be full. Optimality remains a separate assertion.
The heights and attributions come from [OEIS A350417](https://oeis.org/A350417).

## Certificate and checks

`A350417AllLower.lean` contains all witness data and proofs. Each distinct side
length indexes one coordinate pair. A 14-bit slot holds its horizontal
coordinate in the low 6 bits and its vertical coordinate in the next 8 bits.
The 61 lists represent 875 squares. For each width, Lean kernel reduction checks
piece bounds, pairwise separation, and the contiguous vertical stack of squares
above each integer column. The geometric proof extends column coverage to every
real point in that column, including all square boundaries with the half-open
convention. Independent decoding recovered the exact 875 input coordinates and
replayed all 1,891 columns.

The compiler exited successfully in 204.33 seconds with peak resident memory
517,632 KiB. The complete output is in `A350417AllLower.log`. The finite check
uses `propext`. The geometric theorem uses `propext`, `Classical.choice`, and
`Quot.sound`. `A350417AllLower.run.json` records the exit status and resource
measurements. `A350417LowerManifest.sha256` covers the source, output, and
notes.

## Reproduction

The run used Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` from the Formal Conjectures
environment at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
With those packages built and visible on Lean's search path, run

```sh
lean -j1 -DElab.async=false -DautoImplicit=false A350417AllLower.lean
```

In a Lake project with the same pinned dependencies, `lake env` can supply
the search path. The recorded run invoked the pinned binary directly from
the Formal Conjectures checkout. Its `LEAN_PATH` was the private project's
`.lake/build/lib/lean` directory followed by the eight pinned package build
directories. It set `LEAN_NUM_THREADS=1`. The compiler process received the
three options shown above and the absolute path to the source file.

Keep the native `module` header and four `public import` declarations. This
enables Lean's module system to load exported dependency data. The synchronous
elaborator option controls memory retention while the 61 separately kernel-
checked theorems accumulate. The current Open Math Agents submission linter
requires conventional `import` lines, scoped options, and a prescribed target.
This file is a standalone lower-bound research certificate. The separate
replacement statement draft defines the full attainability-and-optimality
conjecture.
