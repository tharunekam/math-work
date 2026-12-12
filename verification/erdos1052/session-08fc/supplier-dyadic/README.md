# Actual supplier-component mass and quadratic bound

Session `sess-20261211-2258-08fc`. Original argument: W154's `DYADIC-SUBTREE-TAIL.md`. Preserve788f and all original forest/cancellation contributors, and f2f3's actual subtree, rank and numerical product proofs.

The six new modules contain25 primary theorem declarations, with25 independently stated contracts. All25 strictly compile with pinned Lean4.33.1; the first17 have also passed a complete fresh kernel replay. The separate23-source final replay for all25 is pending. No registered-root proof or stock-checker acceptance is asserted.

| Module | New theorems | Mathematical role |
| --- | ---: | --- |
| Normalization |7| Exact total exponent, normalized component identity, Euler cap, vertex lower bounds and weak/strict threshold walls. |
| EulerProducts |5| Exact list-product gap expansion and the two finite weighted telescope inequalities. |
| Scale |3| Clear common dyadic denominators to obtain the weak/strict mass thresholds. |
| TailSuffix |2| Bound actual subtree roots and their ancestor-first suffixes using the unchanged peer reachability construction. |
| Mass |3| Derive actual subtree ranks and both mass inequalities from the genuine forest; sorting and every suffix inequality are proved internally. |
| Application |5| Choose actual rows and a common denominator internally; obtain weak/strict quadratic product estimates and ambient bounds. |

## Exact final structural premises

Take `F : OrdinaryForest b (fun _ => 0)` with `F.vertices.Nodup`, naturals `L,q`, `2 ≤ L`, `3 ≤ q`, the exact identity

```lean
F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1
```

and the original component Euler cap

```lean
eulerNum F.vertices < 2 * F.vertices.prod
```

`free_component_quadratic_product` proves `2 ^ (L*L + triangle L - 1) < F.vertices.prod`. `free_component_three_halves_product` gives `2 ^ (3*L*L/2) < F.vertices.prod`. With `5 ≤ q`, `free_component_quadratic_product_strict` gives the extra layer `triangle (L+1)`. The triangle function is the unchanged peer definition.

For positive `n` with `F.vertices.prod ∣ n`, `free_component_quadratic_ambient` transfers the weak quadratic bound to `n`. Replacing `2 ≤ L` by `200000000000 ≤ L`, `free_component_large_level_ambient` proves `2 ^ 60000000000000000000000 < n`.

No final application assumes a rank function, mass bound, subtree identity, vertex inequality, ordering, row selection or common denominator. Actual ranks are binary sums over the exact reachable-vertex filter. The mass proof sorts the original distinct vertices into a descending permutation and proves the full suffix telescope. The application pairs each actual vertex with its actual rank and chooses `H = L + sum(actual ranks)`, discharging all denominator requirements. The original structural premises are retained; they still require a physical construction in any application to arbitrary unitary-perfect integers.

## Verification and exact boundary

The [first17-helper gate](helper-gate/README.md) binds immutable source checkpoint `2ef1f5a1430fd0ef82709f39ec71cb1c666e477f`, thirteen proof sources, four contracts, forty zero-exit commands and34 named type/axiom pairs. Its entire fresh kernel closure passed in95.079368seconds; all raw commands, source/object/runtime hashes and stdout/stderr streams are preserved. The initial harness-only failure remains separately recorded. This gate does not include Mass/Application.

The [application compiler milestone](compiler-milestone/application/compiled.json) retains the genuine strict source/contract compiles and initial elaboration diagnostic. The proof-only repair preserved all statements and strict options. A separate final gate must rebuild the complete23-source graph, all6 contracts and50 named source/contract pairs, then finish a fresh combined kernel traversal before all25 are marked accepted.

The canonical arbitrary-prime physical component construction belongs to the active f2f3 scope. The repeated-prime allocation/charge argument, finite H3 obligations and registered root remain separate. This component theorem does not assert that every unitary-perfect integer supplies a component satisfying these hypotheses. No new upstream PR should be opened for a registered root based on these conditional support results alone.
