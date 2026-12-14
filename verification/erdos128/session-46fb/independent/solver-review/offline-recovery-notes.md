# D2 solver review: offline recovery record

Session: `sess-20261214-0605-46fb`.

This note preserves measured findings after the executor became offline.
No new search or Lean execution occurred during recovery. The two adaptive
generator files were reconstructed from retained creation-tool source and
matched their independently recorded pre-outage SHA256 hashes exactly.
The verifier source was reconstructed from its complete retained creation
call; its pre-outage digest had not been printed, so no historical digest
match is claimed for that file.

## Adaptive conditional continuation

`adaptive_squares.py` retains the original integer-square family, six-cut
batch, numerical LP formulation, and unchanged `recursive_sos.exact_sos`.
It normally stops after24 separation rounds. If the bound after round24 is
at most `201/5000 = 0.0402`, it permits up to12 further rounds. No Horn forms,
larger square scales, covariance transformations, or row normalization are
used by this variant.

`adaptive_frontier.py` accepts an explicit signed seed path and keeps every
output conditional on that path. All records bind the exact graph/domain,
orientation, source hashes, seed bytes/hash, ordered seed inequalities, and
adaptive rule. Output and resumed caches must lie within the runner's own
`independent/solver-review` directory. A different seed or binding is rejected.

Invocation from the workspace root, for example:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python math-work/verification/erdos128/session-46fb/independent/solver-review/adaptive_frontier.py --seed-node SEED.json --mask 24575 --heavy 0,1,2,3,4,5,6,7 --alpha 2/5 --order 0,5 --node-limit 500 --output math-work/verification/erdos128/session-46fb/independent/solver-review/frontier.json
```

Add `--probe-only` to inspect one cell. Other options are `--max-depth 40`,
`--split-mode capacity-first` or `dual-capacity`, and repeatable
`--resume-dir PATH`. A seed JSON must have the exact D2 `domain` object and
`path` as a list of `[fourteen_integer_coefficients, "exact fraction"]`
pairs. Additional ancestry/source metadata is preserved cryptographically
through the complete seed-file hash, but ancestry still needs independent
checking against the original split tree.

`verify_frontier.py` replays a complete conditional q-subtree with Fraction
arithmetic, the immutable original graph, maximal independent-set row order,
capacity-dual checker, and direct ordered witness-energy expansion. It does
not import the optimizer. Its source and seed identity checks use recorded
absolute paths, so run it in the same source checkout before archiving the
packet; subsequent cross-environment replay requires preserving those paths
or a separately reviewed portable replay procedure.

## Observed pre-outage tests

| Seed | Round24 bound | Adaptive outcome | Exact replay |
|---|---:|---|---|
| 184 | 0.04000403251568225 | Closes at round25,150 searched squares | Pass |
| 178 | 0.04161843348580173 | Stops at24,144 squares; remains open | No closed claim |

The node184 certificate uses65 facet products,16 integer squares, and12
feasible half policies. Every capacity dual, mixture normalization, and all
105 residual monomial coefficients passed exact replay; two residuals were
positive. Same-seed cache resume also passed exact replay. A node184 cache
supplied with node178 as its seed was rejected with
`conditional cache binding mismatch`.

`observed-probe-summary.json` records the packet hashes and observed test
outputs. Full q-packet bytes and complete signed seed paths were inaccessible
after the outage and were not reconstructed. That summary is an observation
record, not a replacement proof packet. No complete D2 or Lean acceptance
is claimed.

## Measured dead ends

### Larger scales and covariance directions

The ordinary small-scale family closed node184 at round25. Scales through64
took53 rounds; adding covariance-centered directions took59. At60 rounds:

| Seed | Small scales | Scales through64 | Centered plus larger scales |
|---|---:|---:|---:|
| 178 | 0.04136046706039476 | 0.041519146151759605 | 0.041517891304962876 |
| 187 | 0.04174582166574233 | 0.04192341082110327 | 0.041868163810916695 |

DEAD_END for adopting either variant from these measurements. This is a
finite performance observation, not a claim that such directions can never
help another cell. The adaptive variant retains the original small scales.

### Horn copositive forms

For nonnegative a,b,c,d,e, the valid five-cycle form is

`H = (a+b+c+d+e)^2 - 4*(a*b+b*c+c*d+d*e+e*a) >= 0`.

If b>=c, then
`H = (a-b+c+d-e)^2 + 4*d*(b-c) + 4*c*e`.
If c>=b, then
`H = (a+b-c+d-e)^2 + 4*a*(c-b) + 4*b*e`.

All24,024 unscaled coordinate five-cycle forms were already nonnegative at
archived moments178,179,182,184,187,188. Positive diagonal scalings produced
some genuine five-positive-variable violated forms, but did not materially
improve closure. At the same324-square budget:

| Seed | Ordinary squares | Horn augmentation |
|---|---:|---:|
| 178 | 0.041375004437339026 | 0.0413829941963205 with12 Horn forms |
| 187 | 0.041759122098950816 | 0.04175368601471761 with59 Horn forms |

Neither cell closed. Additional valid constraints changed the finite
separator trajectory, so these comparisons do not claim monotonicity for
different chosen square sets. DEAD_END for current adoption: no Horn
semantics were added to the live generator, adaptive runner, or Lean checker.

### Split selection

At178 the existing capacity split gave child bounds0.04012875 and0.04015818;
a negative-square split gave0.04155552 and0.04143265. At187 the capacity split
closed one child exactly at0.03998421; both negative-square children remained
above0.04183. The dual-price selector chose the same capacity split on both
cells. These measurements support capacity-first splitting on larger gaps
and the narrowly gated extra square rounds near1/25.

## Source hashes and scope

- adaptive_frontier.py: `92af8e14914b4bdfe42567ef3deb3dae3e0ccfbf07cae4183f843570cb2faf6b`
- adaptive_squares.py: `e53e70706670ed925f2e11ad2f718c40e92a2d2c33ad375dab1ef2d398039cbd`
- verify_frontier.py: `f3ec73bfbf2d88eed53cbb5aa68806dc53eaaa12f66db4b3609be44fe8a35ab8`

No shared branch, live source, active cache, workflow, or Git ref was mutated
by this child agent. Recovery writes created unattached Git blobs for root's
later atomic commit assembly.
