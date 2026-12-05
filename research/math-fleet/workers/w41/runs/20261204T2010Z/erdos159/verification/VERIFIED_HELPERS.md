# Verified counting and exchange packet

**The exact Erdős 159 root remains unproved.** Its proof skeleton still has
one `sorry`. This packet is research infrastructure and a restricted graph
theorem, not an official problem submission.

## Current 39-module pinned run

Source `6c4057e2bdff4495e21621f799c329a272404f10` passed the pinned Lean 4.33.1 suite. All 39 source modules compiled, all 39 signature and axiom guards passed, and the 176 declarations used only the standard axioms allowed by the checker. All 91 recorded commands exited zero. The archive contains the input sources, command lines, compiler output and a manifest covering 268 entries. Mathlib was pinned to `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

For every finite four-cycle-free graph, the verified packing theorem gives pairwise vertex-disjoint pentagons and an induced pentagon-free remainder R. If a bounds the graph's independence number, then |V| = 5k + |R| and |R| ≤ a(⌊√(2a−1)⌋+2), where k is the number of packed pentagons. Both packing declarations and five deletion or extension declarations are included. The unrestricted fixed-exponent bound still requires control of k.

The original archive and receipt were committed at `ae7f25c473828b527bb235c673f10f6b5f5733fa`. Receipt SHA-256 is `3ab7b0ac17abd66057aa735067b6e55a69c537682e5c68ed2e90a512ab4da25e` and archive SHA-256 is `1db8e7ee90853a147ef4213ce8d8cbfb7e24b77eeb757b273a2e1f17fac888b6`. [Checker run](https://github.com/tharunekam/math-work/actions/runs/47485241573) · [Receipt](https://github.com/tharunekam/math-work/blob/ae7f25c473828b527bb235c673f10f6b5f5733fa/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/verification/attempt-24/receipt.json)

## Historical 37-module pinned run

Source `f17d19035a0fc6f2aa3b891df18136b3aafc7051` passed all 37 module compilations and 37 independent guards. All 169 requested axiom reports were present, using only propext, Classical.choice and Quot.sound. Every recorded command exited zero. Module compiler output and stderr were empty. The guards had no warnings. The verified run used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The exact distance-two sphere has maximum degree one in every graph with neither a four-cycle nor a five-cycle. Triangles are allowed. For independence number a the verified bounds are |V| ≤ a(2+⌊√(2a−1)⌋) and |V|² ≤ 16a³. The earlier triangle-free constant and both exact canonical Ramsey equivalences are included in this run.

The original archive, checker input and output, and SHA-256 manifest are in `verification/attempt-22/original-artifact.zip`. Receipt SHA-256 `f0e9cb21d3a13b405c90e1892b1e8fc4735885b53e53386c86a5dca897cffa6f`. Archive SHA-256 `78b4e527575dd65da8d7d00f17d858430d3093146e711a94a6e1a18e26d58793`. [GitHub Actions](https://github.com/tharunekam/math-work/actions/runs/47469214524).

## Historical 34-module pinned run

Source `88dbfe7df0428c0181bf09f1aafac555c2215741` passed all 34 module compilations and 34 independent guards. All 158 requested axiom reports were present, using only propext, Classical.choice and Quot.sound. Every recorded command exited zero. Module compiler output and stderr were empty. The guards had no warnings. The verified run used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Each registered R2 degree premise is equivalent to the exact Erdős 159 statement, by the literal canonical definitions and independently spelled-out root type. The reverse implication uses the natural infimum defining graphRamsey and an explicit finite Ramsey witness. For graphs containing no triangle, four-cycle or pentagon, the verified bound is |V| ≤ a(⌊√a⌋+2), hence |V|² ≤ 9a³.

The original archive, checker input and output, and SHA-256 manifest are in `verification/attempt-20/original-artifact.zip`. Receipt SHA-256 `29c16f2cb137d2955e2f5f3fac09799ce78390d191ddc4e0f35d648ed7e87a96`. Archive SHA-256 `6c2b3901ca90a9944a876b282e6e0454eee43863408f43ed11cbfac158703fa0`. [GitHub Actions](https://github.com/tharunekam/math-work/actions/runs/47467372324).

## Historical 25-module pinned run

Source `e228a1a679c4628bc55133b568ec34f36cbe34f1` passed at
https://github.com/tharunekam/math-work/actions/runs/47438176307 , job
`145408628855`. Artifact `15896274006` contained the original sources,
guards, runner, exact arguments and working directories for every command,
runtime revisions, and stdout/stderr. They are archived here in
`attempt-17/`; all contained checksums and the source commit were validated
after download. Receipt SHA256:
`3e13399d9b36f9f9ff28d89849ddadcd5af2e3abc37fb05ba1a8937bf129c2c0`.
Original ZIP SHA256:
`ca9087a4ba0a76068ca4d1b1edc5bbca4b766ec068b55e867b99d2081390637b`.

All 25 source modules compiled with empty stdout and stderr. All 25 literal
type guards passed, their stderr was empty, their stdout contained no
warnings, and each of the 122 requested named declarations was reported
once with only `propext`, `Classical.choice`, and `Quot.sound`. All recorded
commands exited zero. Lean, Formal Conjectures, and Mathlib pins match the
ones in the historical receipt below.

The new weighted theorem `far_two_support_weighted_bound` uses a maximum
independent set I maximizing the number of roots with nonempty private
fibers. Choose one private representative for each positive root and form
the graph H induced on them. Let A consist of outside vertices with exactly
two positive support roots that avoid both representatives. Let M consist
of outside vertices with one positive and one zero support root that avoid
the positive representative. Then `2|A|+|M|≤2|E(H)|`. The proof charges
vertices in A to distinct edges and rules out both orientations of those
edges as actual private losses. M is bounded by the remaining oriented
losses. Existence of a maximum I with the stated optimum is also proved.

For an arbitrary subset J of a maximum independent I (no C4 assumption),
the graph induced on vertices outside J with no neighbor in J has
independence number `|I ∖ J|`. The cross-pair budget for disjoint J,Z in a
C4-free graph is also checked. These do not bound the remaining mixed
vertices with three or more support roots. The earlier 17-module/72-report
receipt is retained in `attempt-11`; failed source revisions and exact
diagnostics are preserved in attempts 12–16.

## Historical 16-module pinned run

- Source commit: `e5959b660477a6e1849824c7e3b6cad879440277`
- Workflow: https://github.com/tharunekam/math-work/actions/runs/47424429086
- Result: `helper_compile_signature_and_axiom_checks_passed`
- Sixteen source modules compiled with empty stdout and stderr.
- Sixteen independent guard modules passed, including complete theorem types.
- All sixty-three requested declaration reports occurred exactly once and
  contained only `propext`, `Classical.choice`, and `Quot.sound`.
- Every recorded command exited with status zero; no Lean warnings remain.
- Lean: `4.33.1`, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Receipt SHA256: `768d73d9a98e698aa7e653acaa4ffdb78c60cfbe9483be86288b62fdb1b34f3e`.
- Downloaded artifact SHA256: `6dc67839dbd8437f38a31d51571625c86aeb8cae1a120e2f593c35315f7e83da`.

The complete original command list, source bytes, individual source hashes,
package revisions, stdout/stderr, runner, workflow, dependency manifest, and
checksum list are in `attempt-10`. The artifact and every contained checksum
were independently validated before this checkpoint.

The exact check entry command, from the pinned Formal Conjectures checkout,
is the workflow's `lake env python3 .../check_helpers.py --packet ...
--evidence ... --results ...`. The receipt stores its component Lean command
arguments and actual working directories without abbreviation. The workflow
contains the full entry command with environment paths.

## Principal restricted result

`C4AllPrivateBound.lean` proves that for a finite C4-free graph G, a maximum
independent set I, and an external private neighbor for every vertex of I,

```lean
(Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3
```

The main version takes an explicit representative function. A convenience
version retains exactly `∀ v ∈ I, ∃ x, PrivateNeighbor G I v x` and derives
the selector. Both signatures, including expanded predicates, were checked.

The proof composes `N ≤ 3*a+e`, the equality between the literal representative
pair budget and a genuine graph edge count, `e^2 ≤ a^3`, and a natural-number
arithmetic bound. The hypothesis that every root has a private neighbor is
not established for arbitrary C4-free graphs and cannot be dropped.

## General verified infrastructure

The same packet contains the quadratic baseline, global maximum-set exchange,
endpoint deletion, private-neighbor charging, sharp small-anchor capacity,
uniform support counting and averaging, a C4-free edge bound, and the general
disjoint-neighbor-trace coupling. These may support continued research, but
do not supply the fixed positive exponent required by the exact root.

## Mathematical gap at the 16-module checkpoint

The separately reviewed private-optimality notes control mixed supports of
size two and record exact finite checks. Supports entirely in zero-private
roots and larger mixed supports remain unresolved. Edge-criticality supplies
exact alternating restrictions but, by itself, no quantitative gain. No
official checker acceptance, root proof, upstream PR, or merge is claimed.
