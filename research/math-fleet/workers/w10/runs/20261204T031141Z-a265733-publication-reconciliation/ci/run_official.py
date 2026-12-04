"""Run the canonical checker on the single source bound by the request."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True).strip()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def write(path, obj):
    path.write_text(json.dumps(obj, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser()
    for name in ('request', 'source', 'canonical', 'formal', 'results'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    q = json.loads(args.request.read_bytes())
    result = args.results.resolve()
    result.mkdir(parents=True, exist_ok=True)
    canonical, formal, archive = [p.resolve() for p in (args.canonical, args.formal, args.source)]
    receipt = {'kind': 'official_checker_execution', 'phase': 'input_verification',
               'workflow_commit': os.environ.get('GITHUB_SHA'), 'run_id': os.environ.get('GITHUB_RUN_ID'),
               'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'), 'upstream_merge': None,
               'official_raw_verdict': None, 'verified_accepted': False}
    shutil.copyfile(args.request, result / 'request.json')
    verdict_file = result / 'verdict.json'
    require(not verdict_file.exists(), 'Fresh result directory required')
    try:
        for repo, key in ((canonical, 'canonical_commit'), (formal, 'formal_commit')):
            require(git(repo, 'rev-parse', 'HEAD') == q[key], f'{key} differs from request')
        require(q['triggering_checkout'] == 'GITHUB_SHA', 'Unrecognized research packet ref')
        require(git(archive, 'rev-parse', 'HEAD') == receipt['workflow_commit'], 'Research packet checkout differs from triggering commit')
        receipt['source'] = {'commit': receipt['workflow_commit'], 'path': q['source_path']}
        receipt['historical_archive'] = {'commit': q['historical_archive_commit'], 'path': q['historical_archive_path']}
        require(git(canonical, 'rev-parse', 'HEAD^{tree}') == q['canonical_root_tree'], 'canonical root tree mismatch')
        for path, oid in q['canonical_subtrees'].items():
            require(git(canonical, 'rev-parse', 'HEAD:' + path) == oid, f'canonical subtree differs at {path}')
        observed = {}
        for path, binding in q['input_files'].items():
            raw = (canonical / path).read_bytes()
            observed[path] = {'git_blob': git(canonical, 'rev-parse', 'HEAD:' + path), 'sha256': sha(raw)}
            require(observed[path] == binding, f'Checker dependency differs at {path}')
        receipt['input_files'] = observed
        raw = (archive / q['source_path']).read_bytes()
        require(sha(raw) == q['source_sha256'] and len(raw) == q['source_bytes'], 'Candidate source digest or size mismatch')
        require(git(archive, 'rev-parse', 'HEAD:' + q['source_path']) == q['source_git_blob'], 'Candidate Git blob mismatch')
        path = q['proof_path']
        require(path == 'proofs/oeis-a265733.R1.H1.lean', 'Unexpected target file')
        require(not git(canonical, 'ls-tree', 'HEAD', '--', path), 'An incumbent occupies the target on this pinned base')
        manifest = (formal / 'lake-manifest.json').read_bytes()
        require(sha(manifest) == q['lake_manifest_sha256'], 'FormalConjectures manifest changed')
        require((formal / 'lean-toolchain').read_text().strip() == q['lean_toolchain'], 'Toolchain differs')
        require(git(formal / '.lake/packages/mathlib', 'rev-parse', 'HEAD') == q['mathlib_commit'], 'Mathlib differs')
        require(q['lean_compiler_commit'] in (result / 'lean-version.txt').read_text(), 'Lean compiler differs')
        candidate = canonical / path
        candidate.parent.mkdir(parents=True, exist_ok=True)
        candidate.write_bytes(raw)
        (result / 'candidate.lean').write_bytes(raw)
        (result / 'lake-manifest.json').write_bytes(manifest)
        (result / 'lean-toolchain').write_bytes((formal / 'lean-toolchain').read_bytes())

        # Save the official implementation's guard and resource-limit lines for
        # inspection. The job supplies no extra Lean or linter flags.
        lines = []
        for rel in ('tools/check.sh', 'tools/oma_stage.lean', 'tools/oma_audit.lean'):
            for n, line in enumerate((canonical / rel).read_text().splitlines(), 1):
                if re.search(r'timeout|ulimit|\s-M\s*[0-9]|#print axioms|example :|guard|memory', line, re.I):
                    lines.append(f'{rel}:{n}: {line}')
        (result / 'official-guard-and-limits.txt').write_text('\n'.join(lines) + '\n')
        environment = {k: v for k, v in os.environ.items() if not k.startswith(('GH_', 'GITHUB_', 'OMA_'))}
        environment['OMA_FC'] = str(formal)
        command = ['bash', 'tools/check.sh', path, str(verdict_file)]
        receipt.update(phase='official_checker_running', command=command,
                       outer_timeout_seconds=q['outer_watchdog_seconds'],
                       source_sha256_before=sha(candidate.read_bytes()))
        write(result / 'receipt.json', receipt)
        start = time.monotonic()
        with (result / 'official.log').open('wb') as log:
            proc = subprocess.Popen(command, cwd=canonical, env=environment, stdout=log,
                                    stderr=subprocess.STDOUT, start_new_session=True)
            try:
                rc = proc.wait(timeout=q['outer_watchdog_seconds'])
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                receipt['outer_timeout'] = True
                rc = 124
        receipt.update(phase='checker_finished', exit_code=rc,
                       wall_seconds=round(time.monotonic() - start, 3),
                       source_sha256_after=sha(candidate.read_bytes()))
        require(verdict_file.is_file(), 'Official checker produced no verdict')
        verdict_raw = verdict_file.read_bytes()
        verdict = json.loads(verdict_raw)
        receipt.update(official_raw_verdict=verdict.get('verdict'), verdict_sha256=sha(verdict_raw))
        require(rc == 0 and verdict.get('verdict') == 'accepted' and verdict.get('ok') is True,
                'Canonical checker did not accept this run')
        require(receipt['source_sha256_after'] == q['source_sha256'], 'Candidate changed')
        require(all(sha((canonical / path).read_bytes()) == v['sha256'] for path,v in observed.items()),
                'Tracked checker input changed during the run')
        for field, value in {'file': path, 'target': q['target'], 'theorem': q['theorem'],
                             'type': 'step', 'polarity': 'proof', 'prerequisite': q['prerequisite']}.items():
            require(verdict.get(field) == value, f'Unexpected verdict {field}')
        require(verdict.get('errors') == [], 'Official verdict contains errors')
        log = verdict.get('log', '')
        match = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
        require(bool(match) or "'OMA.solution' does not depend on any axioms" in log, 'Missing solution axiom report')
        axioms = [a.strip() for a in match[1].split(',') if a.strip()] if match else []
        receipt['axioms'] = axioms
        require(set(axioms) <= {'propext','Classical.choice','Quot.sound'}, 'Unexpected solution axiom')
        require('OMA_AUDIT_' in log, 'Missing canonical audit marker')
        receipt.update(verified_accepted=True, phase='accepted')
    except Exception as e:
        receipt['error'] = str(e)
        print(str(e), flush=True)
        return 1
    finally:
        write(result / 'receipt.json', receipt)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
