# Complete q = 7841 helper verification

This packet compiles the complete `Chain7841.lean` candidate and audits every one
of its 65 theorem declarations. It reuses the published shared helper engine and
the original checker, Formal Conjectures, compiler, action and installer pins.
No running bounds file or shared engine file is changed by this packet.

## Files for research/math-fleet/w35

| Local source | Repository destination |
| --- | --- |
| `w35-work/Chain7841.lean` | `research/math-fleet/workers/w35/chain7841/Chain7841.lean` |
| `hosted-draft/q7841_verify.py` | `research/math-fleet/workers/w35/hosted/q7841_verify.py` |
| `hosted-draft/q7841_packet.json` | `research/math-fleet/workers/w35/hosted/q7841_packet.json` |
| `hosted-draft/q7841_check.yml` | `.github/workflows/math-fleet-w35-q7841-check.yml` |

Optional review artifacts are `q7841_review.json` and
`q7841_expected_types.lean`. The separate conditions packet can remain archived;
its three lemmas are included and audited in this full candidate.

## Source and audit coverage

The frozen candidate has 350,978 bytes, below the shared 512 KiB source limit.
Its SHA256 is
`87b636d09be2f941e749bd94768ebf783cfc4b2905e881755301503b91283c31`.
The manifest and driver require exactly these declarations, in source order:
four abundance/bounds lemmas, three successor-condition lemmas, 55 tree-node
lemmas numbered 54 down to 0, the core factor-chain lemma, the balance
contradiction, and the n-level exclusion wrapper.

Every declaration receives the shared positioned `#print axioms` audit. The
allowed transitive axioms remain only `propext`, `Classical.choice` and
`Quot.sound`. The shared source scanner, immutable source/hash checks, canonical
ancestor staging and compiler/runtime checks remain active.

Two fixed full-forall guards check the public interfaces directly against bare
root-qualified theorem constants:

- `OMA.W35.w35_k_q7841` takes the odd-prime set hypothesis, `5 ∉ P`, the exact
  unitary-perfect balance equation and `2^(2*7841)+1 ∣ 2^m+1`, and concludes
  `False`.
- `OMA.W35.not_dvd_7841` takes `IsUnitaryPerfect n`, the exact odd square-divisor
  condition, `n.factorization 5 = 4` and `padicValNat 2 n % 4 = 2`, and concludes
  `¬ 7841 ∣ padicValNat 2 n`.

The fixed expected-types SHA256 is
`1f5577ce959ff7c7e513b3ff0a18983e6080572ab9404990272cb686baa9d1a5`.
Both guards match the frozen source headers and were independently reviewed by
the proof author. The driver never derives these expected types from the
candidate at verification time.

## Execution and scope

```sh
python3 -I evidence/research/math-fleet/workers/w35/hosted/q7841_verify.py \
  --evidence evidence --checker checker --formal formal --results results
```

The workflow has read-only permissions, is restricted to the w35 branch of
`tharunekam/math-work`, and triggers only for its own source/workflow/packet or
shared verification dependencies. Complete sources, exact commands, compiler
output, hashes and axiom reports are retained even on failure. The isolated
source path avoids retriggering the original six-helper workflow.

Successful output has `scope: q7841_helper_validation_only`,
`status: q7841_validated` and `q7841_checked: true`. `official_checked`,
`target_complete` and `upstream_merged` remain false: this is one of eleven cases
in the claimed H1 target, and the official complete-target checker is still
required once every case is finished.

Python syntax, both exact interface headers, all 65 audit positions, source
identity, inherited source restrictions, workflow scope and read-only permissions
passed the preparation checks. The new Lean proof still requires hosted
compilation. Existing bounds and shared-helper files retain their frozen hashes.
