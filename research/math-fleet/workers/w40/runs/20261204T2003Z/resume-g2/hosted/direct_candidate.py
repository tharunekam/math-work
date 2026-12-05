"""Evaluate the actual W40 single-file candidate with authenticated, prebuilt canonical imports."""
import json
import os
from pathlib import Path
import subprocess
import sys

import native_lake as native

HERE = Path(__file__).resolve().parent
PACKED = HERE.parent / 'packed/sequential'
ARTIFACT = Path('verified').resolve()
EXPECTED_ZIP = 'eaf517a9642b07e2c647d85a10d0d60c10e0be4ab0712f3d062688e955a200a1'
PROOF_SHA = '855c75d948b51ea3b74ab32398f0c26f2661db7598871d4ac609145f54e39555'


def prepare():
    certificate = json.loads((HERE.parent / 'reflection/hosted-canonical/github-artifact.json').read_bytes())
    if certificate['artifact_sha256'] != EXPECTED_ZIP or certificate['artifact_id'] != 15902364165:
        raise ValueError('Unexpected prior canonical artifact')
    canonical = {k: v for k, v in certificate['member_sha256'].items() if k.startswith('canonical/')}
    for name, digest in canonical.items():
        if native.sha(ARTIFACT / name) != digest:
            raise ValueError('Canonical dependency differs from authenticated artifact: ' + name)
    req = json.loads((PACKED / 'official-request.json').read_bytes())
    original = PACKED / Path(req['submission']).name
    if native.sha(original) != PROOF_SHA or original.stat().st_size != 236582:
        raise ValueError('Unexpected candidate')
    target = 'OMA.' + native.FINAL_MODULE.removeprefix('OMAReductions.') + '.H1'
    audit = '\nexample : _root_.' + target + ' := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n'
    submitted = native.RESULTS / 'DirectCandidate.lean'
    submitted.write_bytes(original.read_bytes() + audit.encode())
    lean = subprocess.check_output(['elan', 'which', 'lean'], cwd=native.FC, text=True).strip()
    paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True, cwd=native.FC).strip()
    search = [str(ARTIFACT / 'canonical')] + [str((native.FC / v).resolve()) for v in paths.split(os.pathsep) if v]
    native.write(native.RESULTS / 'direct-inputs.json', {
        'candidate_commit': 'b6e996855affb8390f983b67aa81ac6588982486', 'submission_sha256': PROOF_SHA,
        'original_bytes': original.stat().st_size, 'audit_suffix': audit, 'source_checked_sha256': native.sha(submitted),
        'dependency_run': 47450994671, 'dependency_artifact': 15902364165, 'canonical_files': canonical,
        'toolchain': subprocess.check_output([lean, '--version'], text=True).strip(), 'command': [lean, '--json', submitted.name],
        'cwd': str(native.RESULTS), 'LEAN_PATH': os.pathsep.join(search), 'official_checker': False})


def run():
    d = json.loads((native.RESULTS / 'direct-inputs.json').read_bytes())
    native.measured(d['command'], native.RESULTS, 'direct-candidate', dict(os.environ, LEAN_PATH=d['LEAN_PATH']))
    messages = [json.loads(line) for line in (native.RESULTS / 'direct-candidate.log').read_text().splitlines() if line]
    expected = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if any(m['severity'] == 'error' for m in messages) or not any(m.get('data', '').strip() == expected for m in messages):
        raise ValueError('Missing clean axiom audit for the candidate')


if __name__ == '__main__':
    native.RESULTS.mkdir(exist_ok=True)
    if sys.argv[1:] == ['prepare']:
        prepare()
    elif sys.argv[1:] == ['run']:
        run()
    else:
        raise SystemExit('Use prepare or run')
