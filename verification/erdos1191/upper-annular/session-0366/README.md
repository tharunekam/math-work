# Actual annular proxy upper mass

Session: `sess-20261211-2239-0366`

Problem branch: `swarm/problem-Erdos1191.erdos_1191.parts.i`

Immutable dependency baseline: `f1741d46df71efeb21c63c00227de8857a11f7b3`

## Status and ownership

The two owned sources and four independent expanded contracts are **source-reviewed candidates; native acceptance is pending**. The exact claims were pushed and read back at `50fba6d8fc3b1da7325e5b08853736179e3ca41f`, 2026-12-12T01:05:57Z. They cover `actual_annular_upper_shell_0366` and `actual_annular_upper_mass_0366`, their two new Lean files, this evidence directory and its dedicated workflow. The previous finite numerical-assembly scopes were proved and released at `fc8c1732e0f88f5c88509b65a9c82291b2524c7d`; their accepted sources and evidence remain unchanged.

This packet derives an upper estimate on the actual marked annulus from the original eventual means. It does not resolve the isolation argument, registered H2/root, stock acceptance or upstream submission.

## Exact mathematical statement

Use the original endpoint code `b : ℕ → ℕ`, `EndpointTriangle.Consistent b`, and the original eventual two-sided means

```text
∀ k ≥ J, 4^k ≤ m * value b (4^k)
∀ k ≥ J, value b (4^k) ≤ M * 4^k.
```

For arbitrary natural `D`, indices `i ≤ j`, and `2*(J+1) ≤ i+1`, let

```text
P = (markPrefix b (4^j)).filter (fun a => 4^i < a)
W = ∑ a ∈ P, AssignedProxyWeightCCA8.proxyWeight D a
A = 1067008*m^2*M^2 + 1.
```

The exact claimed conclusion is

```text
i*W^2 ≤ 4*A*(j-i)^2*D^2.
```

The physical annulus is open on the left and closed on the right, `(4^i,4^j]`. The theorem permits `D=0` and `i=j`. It assumes no positive weight scale, desired upper mass, critical profile or shell population estimate. All available zero cases follow from the literal original premises; no nondegeneracy condition is silently added.

## Four public interfaces and proof

`AnnularUpperShell0366.shell_mass_sq_le_count` first works for arbitrary `b`, with no consistency or mean premise. On the literal shell `E_t=(4^t,4^(t+1)]`, put `X_t=∑ a∈E_t, proxyWeight D a`. Finite Cauchy, the original pointwise bound `a*(proxyWeight D a)^2≤D^2`, and `E_t.card≤count b (t+1)` give

```text
4^t * X_t^2 ≤ (count b (t+1))^2 * D^2.
```

`AnnularUpperShell0366.shell_mass_upper` applies unchanged `UniformCounts.critical_upper` at `t+1`. Its original late condition and mean bounds give `(t+1)*(count b (t+1))^2≤A*4^(t+1)`. Multiply the shell inequality and cancel the positive natural `4^t`, obtaining

```text
(t+1)*X_t^2 ≤ 4*A*D^2.
```

`AnnularUpperMass0366.annular_sum_eq_sum_shells` proves, for any natural-valued weight `f`, that the weight on `(4^i,4^j]` equals the sum of weights on the disjoint shells indexed by `Finset.Ico i j`. Its induction includes `i=j`; adjacent shells neither omit nor duplicate a boundary point.

`AnnularUpperMass0366.actual_annular_proxy_mass_upper` transports the late condition from `i+1` to every shell index `t+1`. Since `i≤t+1`, summing the shell upper estimates bounds `i*∑ X_t^2` by `(j-i)*4*A*D^2`. A second finite Cauchy gives `W^2≤(j-i)*∑ X_t^2`. Combining these gives the exact claimed coefficient and the two factors of `j-i`.

`ExpectedTypes.lean` independently spells out all four statements with the original fully qualified `markPrefix`, literal filter predicates, endpoint value, consistency and natural proxy. It introduces no substitute annulus definition or weaker hypothesis.

## Frozen candidates

| File | Bytes | SHA256 |
| --- | ---: | --- |
| AnnularUpperShell0366.lean | 3,932 | `00c3bf1ff51d8233790943087e91826a3561225031f3f1e0087797ad7507dfac` |
| AnnularUpperMass0366.lean | 4,994 | `8c61bce8a98402bdfadfd51a35db1e36352d518fa7c5de2721eee2da0cfbdb87` |
| ExpectedTypes.lean | 2,699 | `da9eece5b13a584417b838b095becb6319f29d1c8b1972ebeb8f61f1e0e51f59` |
| check.py | 25,505 | `96491edb779a3d2459ad6305340db4c531623a8c5a37856525a76babab1b953a` |
| source-bindings.json | 38,948 | `5b460cfb7cfdae7645561e2142f0370ded2f0c983e91d1b23a7c28215186b509` |

The main source imports both `Mathlib` and `AnnularUpperShell0366`. The gate and manifest bind those actual imports exactly. The preliminary one-import inventory was corrected before launch; the Lean source was not changed.

## Genuine native verification gate

The dedicated workflow `.github/workflows/e1191-upper-annular-0366.yml` has read-only repository permissions and pinned checkout/upload actions. It stages ten byte-identical dependency modules from the immutable baseline, the two new proofs and the independent contracts: thirteen target modules total. It regenerates `W96WeightInput` using the original extractor and original 49,777-byte candidate, checking the exact generated 43,672-byte source, SHA256 `09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8`.

The exact runtime is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The release archive, Lean/lake/leanchecker executables, package manifest and all nine dependency revisions are independently bound.

Acceptance requires the separately measured original extraction and all 43 setup/proof commands to succeed. Each of the thirteen targets must compile with `-j1 -DElab.async=false -DwarningAsError=true --json`, pass its exact source-located recursive axiom audit, and undergo a separate `leanchecker -v` target replay. The complete public inventory has 108 generated reports plus 18 original print reports. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. All 27 native objects and required companions, exact source/audit bytes, commands, raw streams, resource receipts and metadata must be retained.

`source-review.json` and `source-only-preflight.json` document the independent mathematical, signature, original-byte and gate review. Root reviewed both full sources, all four contracts and the changes from the accepted numerical gate. Local source/hash checks do not constitute Lean acceptance. This container lacks the full native Mathlib cache and GNU `/usr/bin/time`; the hosted timed gate is retained unchanged. Every failure will be preserved with its genuine diagnostics before a concrete repair is made.

## Attribution and remaining gap

Preserve W96/W9061606, 3727, 6b31, 19c7, b52e, e7c4, polarized-9c42, cca8, c022, 7759, l8f5 and all earlier mathematical and formalization attribution. In particular, the pointwise proxy bound and actual critical count theorem are reused unchanged.

The durable `verification/erdos1191/numerical-assembly/session-0366/ISOLATION_FRONTIER_REVIEW.md` explains why this finite upper estimate alone does not close the collision/isolation endpoint. It is a component for assessing sharper local allowances, not a complete resolution of the registered problem. The historical coarse-estimate dead end remains recorded; neither a numerical test nor a sufficient lower estimate is turned into a necessary property of every actual configuration.
