"""Check exact auxiliary sources on an isolated, pinned GitHub runner.

This runner cannot turn an auxiliary theorem into a root checker acceptance.
It writes only local job artifacts; GitHub permissions are read-only.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

def digest(data):
    return hashlib.sha256(data).hexdigest()

def command(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()

def without_lean_comments(source):
    """Mask nested Lean comments before the supplementary keyword scan."""
    result, index, depth = [], 0, 0
    while index < len(source):
        if source.startswith('/-', index):
            depth += 1
            result.append('  ')
            index += 2
        elif depth and source.startswith('-/', index):
            depth -= 1
            result.append('  ')
            index += 2
        elif depth:
            result.append('\n' if source[index] == '\n' else ' ')
            index += 1
        elif source.startswith('--', index):
            end = source.find('\n', index)
            if end < 0:
                end = len(source)
            result.append(' ' * (end-index))
            index = end
        else:
            result.append(source[index])
            index += 1
    assert depth == 0, 'unclosed Lean block comment'
    return ''.join(result)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--run-root', type=Path, required=True)
    parser.add_argument('--formal-root', type=Path, required=True)
    parser.add_argument('--results', type=Path, required=True)
    args = parser.parse_args()
    root, formal, results = args.run_root.resolve(), args.formal_root.resolve(), args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    request = json.loads((root/'HOSTED_CHECK_REQUEST.json').read_text())
    pins = request['pins']
    version = command(['lake', 'env', 'lean', '--version'], formal)
    actual = {
        'leanVersion': version,
        'formalConjectures': command(['git', 'rev-parse', 'HEAD'], formal),
        'mathlib': command(['git', 'rev-parse', 'HEAD'], formal/'.lake/packages/mathlib'),
    }
    assert 'version 4.33.1,' in version, version
    assert actual['formalConjectures'] == pins['formalConjectures'], actual
    assert actual['mathlib'] == pins['mathlib'], actual
    report = {
        'githubCommit': os.environ.get('GITHUB_SHA'),
        'githubRunId': os.environ.get('GITHUB_RUN_ID'),
        'requestSHA256': digest((root/'HOSTED_CHECK_REQUEST.json').read_bytes()),
        'runtime': actual,
        'rootSolved': False, 'officialRootCheckerRun': False,
        'upstreamSubmitted': False, 'sources': [],
    }
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for source in request['sources']:
        path = (root/source['path']).resolve()
        assert path.is_relative_to(root), path
        data = path.read_bytes()
        assert digest(data) == source['sha256'], source
        text = without_lean_comments(data.decode())
        assert not re.search(r'\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern)\b', text), path
        assert not re.search(r'^\s*axiom\b', text, re.M), path
        started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        tick = time.monotonic()
        argv = ['lake', 'env', 'lean', str(path)]
        try:
            proc = subprocess.run(argv, cwd=formal, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=300)
            code, output = proc.returncode, proc.stdout
        except subprocess.TimeoutExpired as error:
            code, output = 124, (error.stdout or b'') + b'\nHosted auxiliary timeout.\n'
        logfile = source['id']+'.log'
        (results/logfile).write_bytes(output)
        decoded = output.decode('utf-8', errors='replace')
        axioms = {}
        for theorem in source['theorems']:
            found = re.search(re.escape(theorem)+r"'? depends on axioms:\s*\[([^\]]*)\]", decoded)
            if found:
                axioms[theorem] = [x.strip() for x in found.group(1).split(',') if x.strip()]
        valid = code == 0 and set(axioms) == set(source['theorems']) and all(
            set(value) <= allowed for value in axioms.values())
        entry = {
            'id': source['id'], 'path': source['path'], 'sourceSHA256': digest(data),
            'command': argv, 'startedUTC': started,
            'completedUTC': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'elapsedSeconds': round(time.monotonic()-tick, 3),
            'kernelExitCode': code, 'kernelLog': logfile,
            'kernelLogSHA256': digest(output), 'axiomsByTheorem': axioms,
            'checked': valid,
        }
        report['sources'].append(entry)
        # Save each successful or failed result before moving to another source.
        (results/'verification.json').write_text(json.dumps(report, indent=2)+'\n')
        print(decoded, flush=True)
        print('AUXILIARY_RESULT '+json.dumps(entry, sort_keys=True), flush=True)
    report['allAuxiliariesChecked'] = all(entry['checked'] for entry in report['sources'])
    (results/'verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print('AUXILIARY_REPORT '+json.dumps(report, sort_keys=True), flush=True)
    return 0 if report['allAuxiliariesChecked'] else 1

if __name__ == '__main__':
    raise SystemExit(main())
