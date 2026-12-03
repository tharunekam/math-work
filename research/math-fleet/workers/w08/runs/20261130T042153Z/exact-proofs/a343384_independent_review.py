#!/usr/bin/env python3
"""Independent exact-byte arithmetic and source review of the A343384 certificate."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path('/workspace/scratch/860df6b767a1')
OUT = ROOT / 'target-analysis'
REPO = ROOT / 'open-math-agents'
PIN = '127ba4d24a4e46b35eb664a7ee10a3d6579cf554'
EXPECTED = '9aa80a932d71d1d2bbad1a8d5a1fac87f4ea4a3dd8fdf1e0c2c808d299ea670f'
PROOF = OUT / 'oeis-a343384.R1.H1.lean'
WITNESSES = OUT / 'A343384_WITNESSES.json'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_object(path):
    return subprocess.check_output(['git', 'show', f'{PIN}:{path}'], cwd=REPO)

proof_bytes = PROOF.read_bytes()
assert sha(proof_bytes) == EXPECTED
proof = proof_bytes.decode()
source = git_object('reductions/oeis-a343384.R1.lean')
blob = subprocess.check_output(
    ['git', 'rev-parse', f'{PIN}:reductions/oeis-a343384.R1.lean'], cwd=REPO,
    text=True).strip()
assert blob == '28c72240a42b12157495b8f103004a9f136aa21d'
expected_type = ('def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → ∃ a b c d : ℕ, '
                 '0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ '
                 'a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 + d ^ 6 / 6 = n')
assert expected_type in source.decode()
assert 'theorem OMA.solution : OMA.R_oeis_a343384_R1.H1 := by' in proof
assert 'import OMAReductions.R_oeis_a343384_R1' in proof
assert '  intro n hmax\n  interval_cases n\n' in proof
code = re.sub(r'/\-.*?\-/', '', proof, flags=re.S)
code = re.sub(r'--[^\n]*', '', code)
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code)
assert len(re.findall(r'^theorem\s', code, flags=re.M)) == 1
pattern = r'^  · exact ⟨(\d+), (\d+), (\d+), (\d+), by norm_num⟩$'
rows = [tuple(map(int, row)) for row in re.findall(pattern, code, flags=re.M)]
assert len(rows) == 1001
assert len(re.findall(r'^  ·', code, flags=re.M)) == len(rows)
json_rows = json.loads(WITNESSES.read_text())
assert len(json_rows) == 1001
checks = []
for n, (a, b, c, d) in enumerate(rows):
    assert min(a, b, c, d) > 0
    terms = [a*a*a//3, b*b*b//4, c*c*c//5, (d*d*d)*(d*d*d)//6]
    assert sum(terms) == n, (n, rows[n], terms)
    assert json_rows[n] == dict(n=n, a=a, b=b, c=c, d=d)
    checks.append(dict(n=n, tuple=[a,b,c,d], terms=terms, sum=sum(terms)))
assert rows[0] == (1,1,1,1)
assert checks[0]['terms'] == [0,0,0,0]
result = {
    'reviewer': '/root/exact_target',
    'reviewed_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'independent_semantic_and_exact_integer_review_passed',
    'compilation_status': 'not_compiled_locally; actual pinned repository checker still required',
    'proof_path': str(PROOF), 'proof_sha256': EXPECTED,
    'proof_bytes': len(proof_bytes),
    'source_main': PIN, 'reduction_blob': blob,
    'reduction_sha256': sha(source), 'exact_h1': expected_type,
    'target_guard': 'OMA.solution : OMA.R_oeis_a343384_R1.H1',
    'witness_json_sha256': sha(WITNESSES.read_bytes()),
    'cases': len(rows), 'n_range_in_lean_row_order': [0,1000],
    'all_4004_variables_strictly_positive': True,
    'all_1001_integer_floor_identities_pass': True,
    'json_matches_actual_lean_rows': True,
    'first': checks[0], 'last': checks[-1],
    'coordinate_minima': [min(row[i] for row in rows) for i in range(4)],
    'coordinate_maxima': [max(row[i] for row in rows) for i in range(4)],
    'unsafe_constructs': [],
    'dependency_review': 'Uses only the exact H1 definition and proof-producing interval_cases/norm_num; does not invoke the open root theorem or H2.',
    'scope': 'Formal initial range n <= 1000, including n = 0. No claim about the open unbounded tail or mathematical novelty.',
    'all_row_checks': checks,
}
(OUT / 'A343384_INDEPENDENT_REVIEW.json').write_text(json.dumps(result, indent=2)+'\n')
report = f'''# Independent review: A343384 finite certificate

**PASS: exact-source, exact-byte, and independent integer-arithmetic review.**
This review does not claim Lean compilation. The normal pinned repository
checker and its axiom report remain the authoritative compilation evidence.

## Frozen inputs

- Proof: `oeis-a343384.R1.H1.lean`, {len(proof_bytes)} bytes.
- Proof SHA256: `{EXPECTED}`.
- Source main: `{PIN}`.
- Reduction blob: `{blob}`.
- Reduction SHA256: `{sha(source)}`.
- Witness JSON SHA256: `{sha(WITNESSES.read_bytes())}`.

## Exact target and arithmetic

The theorem has exactly the existing type `OMA.R_oeis_a343384_R1.H1`.
Its statement quantifies over every natural number `n <= 1000`, and requires
strictly positive natural witnesses `a,b,c,d` satisfying

`a^3 / 3 + b^3 / 4 + c^3 / 5 + d^6 / 6 = n`.

Every division is natural-number division. The independent script parses the
actual 1001 tuple lines from the Lean file in their source order and recomputes
the four integer floors, using multiplication for the cubes and sixth power.
Every identity passes for its exact row number `n = 0,...,1000`; all 4004
coordinates are strictly positive. The separate witness JSON agrees with
every parsed row but is not used as the arithmetic source.

The zero endpoint is preserved: `(1,1,1,1)` yields the four floors
`0,0,0,0`. The last tuple is `{rows[-1]}` and gives the floors
`{checks[-1]['terms']}`, whose sum is 1000. Coordinate maxima are
`{result['coordinate_maxima']}`. There are no skipped, duplicated, or extra
case lines relative to the `interval_cases n` range.

## Source and proof review

The proof imports exactly its existing reduction, declares one solution
theorem, introduces the original upper bound, and uses `interval_cases n`
followed by explicit witnesses and ordinary `norm_num`. It adds no assumptions
and does not invoke the open root theorem or the unbounded H2 obligation.
No `sorry`, `admit`, axiom declaration, `unsafe`, or `native_decide` occurs in
the Lean code after comments are removed. The static target remains unchanged.

This closes only the finite catalog step if the checker accepts the proof;
it does not prove the unbounded representation conjecture. The review script
and JSON preserve the exact independent check for every row.
'''
(OUT / 'A343384_INDEPENDENT_REVIEW.md').write_text(report)
print(json.dumps({k:result[k] for k in ['status','proof_sha256','cases','first','last','coordinate_maxima']}, indent=2))
for name in ['A343384_INDEPENDENT_REVIEW.json','A343384_INDEPENDENT_REVIEW.md']:
    print(name, sha((OUT/name).read_bytes()))
