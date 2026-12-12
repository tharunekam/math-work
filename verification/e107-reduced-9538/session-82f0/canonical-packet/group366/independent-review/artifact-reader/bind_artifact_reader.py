"""Bind the frozen Group366 reader logic to one observed hosted attempt.

Session sess-20261211-2255-82f0. No reader/Lean execution or artifact download.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import ast
import difflib
import hashlib
import json
import os
import re
import subprocess

REPO = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
HERE = Path(__file__).resolve().parent
LOGIC = HERE / 'artifact-reader-logic'
PINS = {
    'source-check.py': '650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee',
    'source-request.json': 'bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b',
    'source-workflow.yml': 'b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b',
    'formal-lakefile.toml': '738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
}

def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def native(head, path):
    return subprocess.run(['git', 'show', head + ':' + path], cwd=REPO,
                          env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('run', 'job', 'workflow'):
        cli.add_argument('--' + name, type=int, required=True)
    cli.add_argument('--head', required=True)
    cli.add_argument('--metadata', type=Path, required=True)
    cli.add_argument('--case373-audit', type=Path, required=True)
    args = cli.parse_args()
    assert min(args.run, args.job, args.workflow) > 0 and re.fullmatch(r'[0-9a-f]{40}', args.head)
    old = (LOGIC / 'audit_artifact.unbound.py').read_bytes()
    assert fp(old)['sha256'] == '4833f0b7a5775a2f1949beed72360b56c49fd3f115ea6ea08e3aaa70b88ee184'
    prior_bytes = args.case373_audit.read_bytes()
    assert fp(prior_bytes)['sha256'] == '62c72064fb1f7fba51922061a8035b77ec44439479433c8372f6d45bb0035690'
    prior = json.loads(prior_bytes)
    assert prior['complete'] and prior['failure'] is None and prior['run_id'] == 48942979994
    run_bytes = (args.metadata / 'run-initial.json').read_bytes()
    jobs_bytes = (args.metadata / 'jobs-initial.json').read_bytes()
    run, jobs = json.loads(run_bytes), json.loads(jobs_bytes)
    assert run['id'] == args.run and run['run_attempt'] == 1 and run['head_sha'] == args.head
    assert run['workflow_id'] == args.workflow and run['event'] == 'push'
    assert run['repository']['full_name'] == 'tharunekam/math-work'
    assert run['path'] == '.github/workflows/e107-packet-group366-82f0.yml'
    assert jobs['total_count'] == len(jobs['jobs']) == 1
    job = jobs['jobs'][0]
    assert job['id'] == args.job and job['run_id'] == args.run and job['head_sha'] == args.head
    assert job['name'] == 'group366-stock-and-native'
    changes = [
        ('RUN = 0', f'RUN = {args.run}'),
        ('HEAD = "0000000000000000000000000000000000000000"', f'HEAD = "{args.head}"'),
        ('WORKFLOW = 0', f'WORKFLOW = {args.workflow}'),
        ('JOB = 0', f'JOB = {args.job}'),
    ]
    new = old
    for before, after in changes:
        assert new.count(before.encode()) == 1
        new = new.replace(before.encode(), after.encode())
    inverse = new
    for before, after in reversed(changes):
        assert inverse.count(after.encode()) == 1
        inverse = inverse.replace(after.encode(), before.encode())
    assert inverse == old and ast.dump(ast.parse(inverse)) == ast.dump(ast.parse(old))
    count = lambda data: sum(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'need' for node in ast.walk(ast.parse(data)))
    assert count(new) == count(old) == 116
    remote_paths = {
        'source-check.py': 'verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate/check.py',
        'source-request.json': 'verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate/request.json',
        'source-workflow.yml': '.github/workflows/e107-packet-group366-82f0.yml',
    }
    controls = {name: native(args.head, path) for name, path in remote_paths.items()}
    controls['formal-lakefile.toml'] = (REPO / 'verification/e107-reduced-9538/session-82f0/canonical-packet/case373/independent-review/artifact-reader/sources/formal-lakefile.toml').read_bytes()
    assert all(fp(data)['sha256'] == PINS[name] for name, data in controls.items())
    request = json.loads(controls['source-request.json'])
    bound_sources = []
    for row in request['stages'] + request['validation_sources']:
        data = native(args.head, row['source_path'])
        assert fp(data) == {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}
        bound_sources.append({'id': row['id'], 'path': row['source_path'], **fp(data)})
    assert len(bound_sources) == 10
    out = HERE / 'artifact-reader'
    assert not out.exists(), 'Do not rebind a frozen reader'
    (out / 'sources').mkdir(parents=True)
    (out / 'metadata').mkdir()
    for name, data in controls.items():
        (out / 'sources' / name).write_bytes(data)
    (out / 'audit_artifact.unbound.py').write_bytes(old)
    (out / 'audit_artifact.py').write_bytes(new)
    (out / 'bind_artifact_reader.py').write_bytes(Path(__file__).read_bytes())
    (out / 'metadata/run-initial.json').write_bytes(run_bytes)
    (out / 'metadata/jobs-initial.json').write_bytes(jobs_bytes)
    diff = ''.join(difflib.unified_diff(old.decode().splitlines(True), new.decode().splitlines(True), fromfile='unbound-Group366/audit_artifact.py', tofile='actual-Group366/audit_artifact.py'))
    (out / 'reader-binding.diff').write_bytes(diff.encode())
    report = {'schema': 'e107-group366-actual-reader-binding-v1', 'session_id': 'sess-20261211-2255-82f0',
              'observed_utc': datetime.now(timezone.utc).isoformat(), 'status': 'ACTUAL_BINDING_PENDING_ROOT_REVIEW_NOT_EXECUTED',
              'unbound_reader': fp(old), 'bound_reader': fp(new), 'logic_manifest': fp((LOGIC / 'staging-manifest.json').read_bytes()),
              'actual_run': {'run_id': args.run, 'job_id': args.job, 'workflow_id': args.workflow, 'head_sha': args.head, 'attempt': 1},
              'exact_substitutions': [{'old': before, 'new': after, 'occurrences': 1} for before, after in changes],
              'exact_inverse_bytes_and_AST': True, 'static_need_sites': 116,
              'prior_case373_audit': fp(prior_bytes), 'native_actual_head_sources': bound_sources,
              'native_actual_head_controls': [{'path': name, **fp(data)} for name, data in controls.items()],
              'expected_inventory': {'stock_stages': 6, 'native_only_sources': 4, 'generated_audits': 4,
                                     'strict_compiler_fresh_kernel_pairs': 14, 'type_examples': 16,
                                     'ordered_axiom_reports': 28, 'positioned_messages': 56, 'raw_commands': 34},
              'reader_executed': False, 'artifact_downloaded': False, 'new_lean_execution': False,
              'group_proved': False, 'all_990_proved': False, 'publication_performed': False}
    (out / 'reader-binding.json').write_bytes((json.dumps(report, indent=2, sort_keys=True) + '\n').encode())
    files = [path for path in sorted(out.rglob('*')) if path.is_file()]
    manifest = {'session_id': 'sess-20261211-2255-82f0', 'status': report['status'],
                'files': [{'path': str(path.relative_to(REPO)), **fp(path.read_bytes())} for path in files]}
    (out / 'staging-manifest.json').write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
    print(json.dumps({'reader': fp(new), 'binding': fp((out / 'reader-binding.json').read_bytes()),
                      'manifest': fp((out / 'staging-manifest.json').read_bytes()), 'files': len(files)}))

if __name__ == '__main__':
    main()
