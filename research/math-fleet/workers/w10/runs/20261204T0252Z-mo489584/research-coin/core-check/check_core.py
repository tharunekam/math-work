"""Compile an immutable group of research lemmas and preserve every verdict."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--formal', type=Path, required=True)
    parser.add_argument('--lean', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    manifest_path = args.root / 'research-coin/core-check/FROZEN_CHECK_INPUT.json'
    manifest = json.loads(manifest_path.read_text())
    shutil.copyfile(manifest_path, args.output / manifest_path.name)
    version = subprocess.run([args.lean, '--version'], cwd=args.formal,
        capture_output=True, text=True, check=True).stdout.strip()
    if 'version 4.33.1,' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise SystemExit('Unexpected Lean compiler')
    receipts = []
    for item in manifest['files']:
        source_path = (args.root / item['path']).resolve()
        if not source_path.is_relative_to(args.root.resolve()):
            raise SystemExit('Source outside packet')
        source = source_path.read_bytes()
        digest = hashlib.sha256(source).hexdigest()
        if digest != item['sha256']:
            raise SystemExit('Exact source SHA-256 mismatch: ' + item['path'])
        destination = args.output / source_path.stem
        destination.mkdir(exist_ok=True)
        shutil.copyfile(source_path, destination / source_path.name)
        started = now()
        command = [args.lean, str(source_path)]
        try:
            result = subprocess.run(command, cwd=args.formal, capture_output=True, timeout=900)
            log, code = result.stdout + result.stderr, result.returncode
        except subprocess.TimeoutExpired as exc:
            log = (exc.stdout or b'') + (exc.stderr or b'') + b'\nCompiler timeout after900seconds.\n'
            code = 124
        (destination / 'kernel.log').write_bytes(log)
        decoded = log.decode('utf-8', errors='replace')
        reports = {}
        for name, content in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", decoded):
            reports[name] = [part.strip() for part in content.split(',') if part.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms", decoded):
            reports[name] = []
        selected = {name: reports.get(name) for name in item['declarations']}
        allowed = all(names is not None and set(names) <= ALLOWED_AXIOMS for names in selected.values())
        receipt = {
            'schema_version': 1, 'kind': 'standalone_research_lemma_check',
            'source': source_path.name, 'source_bytes': len(source), 'source_sha256': digest,
            'started_utc': started, 'completed_utc': now(), 'command': command,
            'kernel_exit_code': code, 'kernel_log': 'kernel.log',
            'kernel_log_sha256': hashlib.sha256(log).hexdigest(),
            'axioms_by_theorem': selected, 'axioms_allowed': allowed,
            'checked': code == 0 and allowed, 'official_checked': False, 'root_solved': False,
            'runtime': {'lean': version,
                'formal_conjectures': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474'},
            'github': {'evidence_commit': os.environ.get('EVIDENCE_COMMIT'),
                'run_id': os.environ.get('GITHUB_RUN_ID'), 'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT')},
        }
        (destination / 'check.json').write_text(json.dumps(receipt, indent=2) + '\n')
        receipts.append(receipt)
        print(decoded, end='' if decoded.endswith('\n') else '\n')
        print('W10_CORE_RECEIPT ' + json.dumps(receipt, separators=(',', ':')), flush=True)
    checked = all(r['checked'] for r in receipts)
    (args.output / 'core-check.json').write_text(json.dumps({
        'schema_version': 1, 'checked_all': checked, 'receipts': receipts,
        'official_checked': False, 'root_solved': False,
    }, indent=2) + '\n')
    return 0 if checked else 1

if __name__ == '__main__':
    raise SystemExit(main())
