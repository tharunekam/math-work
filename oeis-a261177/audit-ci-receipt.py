"""Audit a downloaded Actions evidence archive without extracting it."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

EXPECTED = {
    "file": "proofs/oeis-a261177.R1.H2.lean",
    "type": "step", "problem": "oeis-a261177.R1.H2", "ok": True,
    "kind": "open", "polarity": "proof", "theorem": "OMA.solution",
    "imports": "OMAReductions.R_oeis_a261177_R1", "errors": [],
    "target": "OMA.R_oeis_a261177_R1.H2",
    "prerequisite": "reductions/oeis-a261177.R1.lean",
    "needsReduction": "oeis-a261177.R1",
}
PROOF_SHA = 'b9d03110d2ab5f257e17a088898293ffde5d50f389cdd546e83e257ee37bb50f'
CHECKER_SHA = '9262036acff8e2056eb6177dca88999801347a0a'
FC_SHA = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB_SHA = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOW = {'Classical.choice', 'Quot.sound', 'propext'}

def require(ok, message):
    if not ok:
        raise SystemExit(message)

p = argparse.ArgumentParser()
p.add_argument('archive', type=Path)
p.add_argument('--workflow-commit', required=True)
p.add_argument('--artifact-digest')
p.add_argument('--proof', type=Path, help='Proof file; defaults to the sibling proofs directory.')
args = p.parse_args()
digest = hashlib.sha256(args.archive.read_bytes()).hexdigest()
if args.artifact_digest:
    require(digest == args.artifact_digest.removeprefix('sha256:'), 'Archive digest mismatch')
with ZipFile(args.archive) as z:
    payload = {}
    for name in ('check.log', 'lint.json', 'verdict.json'):
        candidates = [f for f in z.infolist() if Path(f.filename).name == name]
        require(len(candidates) == 1, f'Expected a single {name}')
        require(candidates[0].file_size < 100_000_000, f'Oversized {name}')
        payload[name] = z.read(candidates[0])
log = payload['check.log'].decode()
lint = json.loads(payload['lint.json'])
v = json.loads(payload['verdict.json'])
for k, value in EXPECTED.items():
    require(lint.get(k) == value and v.get(k) == value, f'Wrong lint or verdict field {k}')
require(v.get('verdict') == 'accepted', f"Official result: {v.get('verdict')} -- {v.get('reason')}")
require(v.get('reason') == 'kernel accepted; axioms within propext, Classical.choice, Quot.sound',
        'Unexpected acceptance reason')
for line in (f'Source commit {args.workflow_commit}', f'Proof SHA-256 {PROOF_SHA}', f'Checker {CHECKER_SHA}',
             f'Formal Conjectures {FC_SHA}', f'Mathlib {MATHLIB_SHA}', f"{EXPECTED['file']}: OK"):
    require(line in log.splitlines(), f'Missing exact recorded line {line}')
require('Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' in log, 'Wrong toolchain')
proof_path = args.proof or Path(__file__).resolve().parent / EXPECTED['file']
require(hashlib.sha256(proof_path.read_bytes()).hexdigest() == PROOF_SHA, 'Local proof digest mismatch')
report = v['log'].splitlines()
markers = [n for n, line in enumerate(report) if re.fullmatch(r'OMA_AUDIT_[0-9a-f]{32}', line)]
require(len(markers) == 1, 'Missing or ambiguous official audit marker')
axioms = [line for line in report[markers[0]+1:] if 'axiom' in line]
require(len(axioms) == 1, 'Missing or ambiguous final axiom report')
if axioms[0] == "'OMA.solution' does not depend on any axioms":
    ax = []
else:
    m = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]+)\]", axioms[0])
    require(m, 'Unexpected axiom report')
    ax = [name.strip() for name in m.group(1).split(',')]
    require(set(ax) <= ALLOW, 'Forbidden axiom')
print(json.dumps({'theorem':v['theorem'], 'target':v['target'], 'verdict':v['verdict'],
                  'axioms':ax, 'proof_sha256':PROOF_SHA, 'archive_sha256':digest,
                  'verdict_sha256':hashlib.sha256(payload['verdict.json']).hexdigest()}, indent=2))
