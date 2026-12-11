# Decreasing-list pair mass

Session `sess-20261211-2243-7759` closes the finite pair-weight scope on the
Erdős 1191(i) branch. The existing W96 and 6b31 mathematical work and authorship
remain intact. This packet asserts no solution of the registered bounded-means
case or of the root problem.

## Exact finite statement

For a list `xs : List Nat` satisfying `xs.Pairwise (fun x y => y ≤ x)`,

```lean
(xs.length - 1) * xs.sum ≤
  2 * DecreasingPairWeight7759.leftPairSum xs
```

`orderedPairs` first pairs the head with every element of the tail, then recurses
within the tail. It preserves position multiplicities, so equal values at
different indices remain separate pairs. The two recursive sums are proved equal
to the sums of the first and second coordinates of this explicit pair list.
The pairwise condition is also proved equivalent to the later value being at
most the earlier value on every enumerated pair.

The exact unrestricted identity is

```lean
leftPairSum xs + rightPairSum xs = (xs.length - 1) * xs.sum
```

Decreasing order gives `rightPairSum xs ≤ leftPairSum xs`. Combining these two
facts proves the result. Empty and singleton lists need no extra hypotheses.
No positivity, strict decrease, distinctness, Sidon property, or asymptotic
assumption is added to the finite statement.

## Natural endpoint-weight application

For any natural horizon `N` and any positive strictly increasing list of marks,
the packet also proves

```lean
theorem endpoint_pair_bound (N : Nat) (xs : List Nat)
    (hinc : xs.Pairwise (fun a b => a < b)) (hpos : ∀ a ∈ xs, 0 < a) :
    (xs.length - 1) * (xs.map (fun a => Nat.sqrt (N / a))).sum ≤
      2 * leftPairSum (xs.map (fun a => Nat.sqrt (N / a)))
```

Here natural division and `Nat.sqrt` are the actual integer operations in the
6b31 endpoint-weight framework. Positive denominators make division antitone;
integer square-root monotonicity then gives a decreasing weight list. The latter
property is proved directly from the stock core bounds `Nat.sqrt_le` and
`Nat.lt_succ_sqrt`, using monotonicity of natural multiplication. The earlier
finite theorem applies to this precise mapped list. No bound on the horizon,
nonempty-list condition, endpoint-label consistency, or Sidon assumption is used.
Connecting these sums to the existing labelled-gap endpoint mass remains a
separate obligation.

## Verified source and execution

Source: `lemmas/DecreasingPairWeight7759.lean`, SHA-256
`8a1b792590690a565545048ae5b2c1a4dd3367675829d26760943b8ba1dda573`.

The pinned release is Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The file imports only `Std` and the
stock core module `Init.Data.Nat.Sqrt`; it has no Mathlib dependency.

The actual recorded commands used:

```text
lean -j1 -DElab.async=false -DwarningAsError=true -o <packet>/DecreasingPairWeight7759.olean DecreasingPairWeight7759.lean
lean -j1 -DElab.async=false -DwarningAsError=true Audit.lean
leanchecker -v DecreasingPairWeight7759
```

All three exited zero. Strict compilation had empty stdout and stderr. The
separate kernel replay reported `replaying DecreasingPairWeight7759` and empty
stderr. All fourteen named theorem types and axiom sets appear in `audit.stdout.log`;
their union is exactly `propext`, `Classical.choice`, and `Quot.sound`.
`right_row_sum` uses no axioms. The actual 289,544-byte compiled object is retained
and bound by the receipt.

`receipt.json` records the complete argv, working directories, UTC start and
finish times, elapsed times, exits, source/object hashes, compiler executable
hashes, and hashes of every original output stream. Run `verify.py` with
`PAIR_LEAN_RUNTIME` pointing to the stock release directory to reproduce these
checks. Run `authenticate.py` to rehash the retained source, object and logs and
check all fourteen axiom reports without rerunning Lean.

The first local source attempt used `rfl` for the empty head-row sum; this failed
because `0 * x` required simplification. Replacing it with `simp` completed the
proof without changing any statement. The acceptance above applies to the exact
final source hash, not that earlier attempt.

The first endpoint-adapter attempt used the unavailable `by_contra` tactic in a
core-only proof. Its exact failed source and raw compiler streams are retained
under `diagnostics/adapter-initial/`. The successful source uses `by_cases` with
the same proposition. No theorem statement or import trust was changed to repair
this tactic availability issue.
