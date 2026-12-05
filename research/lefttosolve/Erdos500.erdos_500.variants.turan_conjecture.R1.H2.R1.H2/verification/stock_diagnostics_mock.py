"""Exercise the workflow's supplemental replay with the pinned checker's actual verdict emitter."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import yaml


def steps(path):
    return yaml.safe_load(path.read_text())['jobs']['check']['steps']


def run(original_workflow, candidate_workflow, pinned_checker, temp_dir=None):
    stock_name = 'Verify the target and its axioms'
    baseline = next(s for s in steps(original_workflow) if s.get('name') == stock_name)
    current = next(s for s in steps(candidate_workflow) if s.get('name') == stock_name)
    assert {k: v for k, v in baseline.items() if k != 'id'} == {k: v for k, v in current.items() if k != 'id'}
    replay = next(s for s in steps(candidate_workflow) if s.get('name', '').startswith('Retain full Lean diagnostics'))
    assert replay['continue-on-error'] and "steps.stock.outcome == 'failure'" in replay['if']
    raw_checker = pinned_checker.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw_checker)).encode() + b'\0' + raw_checker).hexdigest()
    assert blob == '86418813a1ec40ac6f59c89920c7201c5788af1a'
    checker = raw_checker.decode()
    emit = checker[checker.index('emit() {'):checker.index('if [ $LINT_OK')]
    messages = [{'fileName': 'OMASubmission_mock.lean', 'severity': 'error', 'pos': {'line': k, 'column': 7}, 'data': f'error-{k}: ' + 'x' * 220} for k in range(1, 701)]
    jsonl = ''.join(json.dumps(m) + '\n' for m in messages)
    mapped = ''.join(f"{m['fileName']}:{m['pos']['line']}:7: error: {m['data']}\n" for m in messages) + 'mock stderr at EOF\n'
    assert len(mapped) > 128 * 1024
    evidence = []
    for code in (0, 1, 2):
        with tempfile.TemporaryDirectory(dir=temp_dir) as temp:
            root = Path(temp)
            check = root / 'checker'
            result = root / 'results'
            for path in [check / 'tools', check / 'proofs', root / 'runner', result]:
                path.mkdir(parents=True)
            (check / 'messages').write_text(jsonl)
            (check / 'mapped').write_text(mapped)
            name = 'proofs/candidate.lean'
            (check / name).write_bytes(b'candidate fixture\n')
            digest = hashlib.sha256((check / name).read_bytes()).hexdigest()
            (result / 'candidate.sha256').write_text(f'{digest}  checker/{name}\n')
            (result / 'memory-scope.txt').write_text('Default hosted runner limit\n')
            (check / 'tools/check.sh').write_text('#!/usr/bin/env bash\nset -uo pipefail\nOUT=$2\nLINT="{}"\n' + emit + '\nMSGS="$(cat messages)"\nLOG="$(cat mapped)"\nif [[ $MOCK_STATUS == 0 ]]; then emit accepted ok "$LOG"; else emit rejected failure "$LOG"; fi\nexit "$MOCK_STATUS"\n')
            env = {**os.environ, 'RUNNER_TEMP': str(root / 'runner'), 'GITHUB_WORKSPACE': str(root), 'ITEM': name, 'OMA_FC': str(root / 'formal'), 'MOCK_STATUS': str(code)}
            original = subprocess.run(['bash', 'tools/check.sh', name, str(result / 'verdict.json')], cwd=check, env=env, check=False)
            assert original.returncode == code
            raw_verdict = (result / 'verdict.json').read_bytes()
            assert len(json.loads(raw_verdict)['log']) == 6000
            receipt = json.dumps({'exit_code': code, 'verdict': json.loads(raw_verdict)})
            (result / 'receipt.json').write_text(receipt)
            subprocess.run(['bash', '-euo', 'pipefail', '-c', replay['run']], cwd=check, env=env, check=True)
            assert (result / 'verdict.json').read_bytes() == raw_verdict
            assert (result / 'receipt.json').read_text() == receipt
            out = result / 'diagnostic-replay'
            if code:
                assert (out / 'exit-code.txt').read_text() == f'{code}\n'
                assert (out / 'lean-messages.jsonl').read_text() == jsonl
                assert (out / 'lean-diagnostics.log').read_text() == mapped
                assert (out / 'verdict.json').read_bytes() == raw_verdict
            else:
                assert not out.exists()
            evidence.append({'authoritative_exit': code, 'supplemental_replay': bool(code)})
    return {'checker_blob': blob, 'unchanged_authoritative_step': True, 'cases': evidence, 'replay_messages': len(messages), 'replay_jsonl_bytes': len(jsonl.encode()), 'replay_mapped_bytes': len(mapped.encode()), 'official_verdict_log_chars': 6000, 'original_workflow_sha256': hashlib.sha256(original_workflow.read_bytes()).hexdigest(), 'workflow_sha256': hashlib.sha256(candidate_workflow.read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original-workflow', type=Path, required=True)
    parser.add_argument('--candidate-workflow', type=Path, required=True)
    parser.add_argument('--checker', type=Path, required=True, help='The official tools/check.sh from the pinned checker checkout.')
    parser.add_argument('--temp-dir', type=Path, help='Optional existing directory for isolated temporary fixtures.')
    args = parser.parse_args()
    record = run(args.original_workflow, args.candidate_workflow, args.checker, args.temp_dir)
    print(json.dumps(record, indent=2, sort_keys=True))
