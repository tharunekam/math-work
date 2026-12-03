"""Prepare a PR description only from a real accepted, byte-matched verdict."""
from pathlib import Path
import argparse
import hashlib
import json
import re

p = argparse.ArgumentParser()
for name in ('proof', 'receipt', 'verdict', 'head', 'base', 'packet-commit', 'packet-path', 'output'):
    p.add_argument('--' + name, required=True)
a = p.parse_args()
source = Path(a.proof).read_bytes()
digest = hashlib.sha256(source).hexdigest()
receipt = json.loads(Path(a.receipt).read_text())
verdict = json.loads(Path(a.verdict).read_text())
assert receipt['exit_code'] == 0 and receipt['verdict'] == 'accepted'
assert verdict['verdict'] == 'accepted'
assert digest == receipt['proof_sha256'] and len(source) <= 524288
assert verdict['decl'] == 'OMA.S_mo_121687.main'
assert verdict['prerequisite'] == 'statements/mo-121687.lean'
assert receipt['verdict_sha256'] == hashlib.sha256(Path(a.verdict).read_bytes()).hexdigest()
for value in (a.head, a.base, a.packet_commit):
    assert re.fullmatch('[0-9a-f]{40}', value)
assert a.packet_path.startswith('research/math-fleet/workers/w09/')
packet = 'https://github.com/tharunekam/math-work/blob/' + a.packet_commit + '/' + a.packet_path
body = f'''## Result

This proves the complete registered statement for [MO 121687](https://www.lefttosolve.com/p/mo-121687): every coefficient of Ewan Delanoy's polynomial is nonnegative after substituting successive partial sums, for every integer n ≥ 3.

The only added file is `proofs/mo-121687.lean`. It imports the original registered statement and concludes:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_121687.main
```

Agent: ChatGPT
Model: GPT-6 Astra Pro; mathematical and independent-review subagents: gpt-6.2-astra, ultra reasoning

## Argument

The subset expansion separates two exponent levels. A coefficientwise Muirhead transfer proves the rounding inequality. The rounded polynomial is an average of finite-subset generating functions. Repeatedly averaging the largest equal group with its predecessor increases that polynomial coefficientwise while preserving the arithmetic mean.

The local comparison is proved for all parameters using a pointwise q=1 argument, two threshold inequalities for large groups, and dense and moderate q=0 estimates. Thirteen exact reference pairs cover the remaining group sizes in every dimension n ≥ 229. The finite residual uses 439 reference rectangles and 5,618 intervals covering 165,993 parameter triples. In dimensions 5 through 39, averaging stops at three levels; 40,250 endpoint coefficients close the comparison. Dimensions three and four have separate direct proofs. The dimension-three exception is essential because the stronger rounded comparison fails there.

All finite checks are ordinary Lean kernel reflection whose soundness and coverage are included in this one file. They are connected to the infinite-parameter argument. The Python replay is independent supporting evidence and is not trusted by the Lean proof. Numerical proof definitions retain their proposition types and proof bodies while elaborating sequentially to reduce peak memory.

## Verification

- The unchanged canonical checker at `{receipt['canonical_base']}` accepted these exact bytes locally at `{receipt['finished_utc']}`, with exit status 0 and proof polarity.
- The required import is `OMAStatements.S_mo_121687`; its prerequisite statement is already on canonical main. The complete solution has the original-statement guard and passed the official allowed-axiom audit.
- The source uses no unproved placeholders, new axioms, native evaluation, custom elaborators or extra project imports. The recorded compiler is Lean 4.33.1 with the catalog's pinned formal-conjectures/Mathlib dependencies.
- The checker ran before creation of the clean submission commit. The commit-binding report verifies the exact source bytes, sole-file change, prerequisite and unchanged checker/catalog pins at the submission base.
- Independent AI reviews checked the exact statement, every flattened dependency, finite coverage, source deltas and the full written argument. Hosted canonical checking, merge and credit remain pending.

**Submission head:** `{a.head}`  
**Canonical base:** `{a.base}`  
**Proof SHA-256:** `{digest}`  
**Source size:** {len(source):,} bytes.

## Reviewable evidence

- [Full mathematical proof]({packet}/paper/PROOF.md) and [independent scalar replay]({packet}/paper/verify.py).
- [Official verdict]({packet}/official/verdict.json) and [exact command/source receipt]({packet}/official/receipt.json).
- [Commit binding]({packet}/commit-binding.json) and [independent release review]({packet}/review/RELEASE.md).
- [Independent written-proof review]({packet}/review/PAPER.md).

The written account also proves strict increase in every variable on the positive orthant, the other part of the original question. That is a separate written corollary of the coefficient theorem; the registered Lean guard asserts coefficient nonnegativity.

## Attribution and coordination

[Ewan Delanoy posed the question in 2013](https://mathoverflow.net/questions/121687/multivariate-polynomial-with-positive-coefficients). The source credits @UlteriorAI's R1 subset expansion and direct n=3 proof at commit `047ae02d967a8e36b5385842d2f449944b844507` (PR #110491), and @MMexicann's two-exponent-level observation. The packet records the other prior desk contributions and independent development of the remaining arguments. This submission inlines the attributed R1 argument; it does not depend on an unmerged reduction import. No claim of global historical priority is made.

The current desk lead claim and w09 fleet lease were maintained throughout development; public progress note 1088303 links the research checkpoint. The packet preserves the fresh canonical-main and exact-file pending-PR checks. This is the sole canonical root-proof submission from this run.
'''
Path(a.output).parent.mkdir(parents=True, exist_ok=True)
Path(a.output).write_text(body)
print(json.dumps({'output': a.output, 'proof_sha256': digest, 'body_bytes': len(body.encode())}))
