#!/usr/bin/env python3
"""Fresh forest-bridge compiler/kernel/type/axiom and original-source audit."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent

def sha(data):
    return hashlib.sha256(data).hexdigest()

def json_write(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def uncomment(source):
    # Preserve strings: forbidden proof commands may not be hidden in a string.
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith('/-', i): depth, i = depth + 1, i + 2
            elif source.startswith('-/', i): depth, i = depth - 1, i + 2
            else: i += 1
        elif source.startswith('/-', i): depth, i = 1, i + 2
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            out.append(source[i]); i += 1
    if depth:
        raise ValueError('unterminated Lean comment')
    return ''.join(out)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=HERE.parents[3])
    ap.add_argument('--runtime-bin', type=Path, required=True)
    ap.add_argument('--plan', type=Path, default=HERE / 'verification-plan.json')
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    repo, runtime = args.repo.resolve(), args.runtime_bin.resolve()
    plan = json.loads(args.plan.read_text())
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    root = output / 'fresh-modules'
    root.mkdir()
    logs = output / 'logs'
    logs.mkdir()
    receipt = {
        'session': plan['session'], 'started_utc': utc(),
        'status': 'RUNNING', 'scope': 'standalone research component; not an upstream stock verdict',
        'published_input_commit': plan['published_input_commit'],
        'plan_sha256': sha(args.plan.read_bytes()),
        'verifier_sha256': sha(Path(__file__).read_bytes()),
        'repo': str(repo), 'fresh_module_root': str(root),
        'commands': [], 'sources': [], 'axioms': {},
        'checker_mode': 'Each selected module replayed in a fresh leanchecker process; imported Init/Std is trusted. This is Lean kernel replay, not an external independent kernel.',
        'runtime': {},
    }
    env = os.environ.copy()
    env['PATH'] = str(runtime) + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = str(root)
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_SRC_PATH', None)

    def run(label, argv, cwd=root, timeout=600, clean=False, expected_stdout=None):
        started = time.monotonic()
        try:
            proc = subprocess.run([str(x) for x in argv], cwd=cwd, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
            code, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as exc:
            code, out, err = 'TIMEOUT', exc.stdout or b'', exc.stderr or b''
        (logs / (label + '.stdout')).write_bytes(out)
        (logs / (label + '.stderr')).write_bytes(err)
        record = {
            'label': label, 'argv': [str(x) for x in argv], 'cwd': str(cwd),
            'environment': {'PATH_prefix': str(runtime), 'LEAN_PATH': str(root),
                            'LEAN_SYSROOT': None, 'LEAN_SRC_PATH': None},
            'exit_code': code, 'duration_seconds': round(time.monotonic() - started, 4),
            'stdout': 'logs/' + label + '.stdout', 'stdout_sha256': sha(out),
            'stdout_bytes': len(out), 'stderr': 'logs/' + label + '.stderr',
            'stderr_sha256': sha(err), 'stderr_bytes': len(err),
        }
        receipt['commands'].append(record)
        json_write(output / 'receipt.json', receipt)
        if code != 0 or (clean and (out or err)) or err:
            raise RuntimeError(f'{label} failed: exit={code}, stdout={len(out)}, stderr={len(err)}')
        if expected_stdout is not None and out.decode() != expected_stdout:
            raise RuntimeError(f'{label}: unexpected stdout')
        print(f'{label}: exit 0; stdout {len(out)} bytes; stderr {len(err)} bytes', flush=True)
        return out

    try:
        for name in ['lean', 'leanchecker']:
            binary = runtime / name
            receipt['runtime'][name + '_binary_sha256'] = sha(binary.read_bytes())
        version = run('lean-version', [runtime / 'lean', '--version']).decode().strip()
        if version != plan['expected_lean_version']:
            raise RuntimeError('Lean version/commit mismatch')
        receipt['runtime']['lean_version'] = version
        checker_source = runtime.parent / 'src/lean/LeanChecker.lean'
        receipt['runtime']['leanchecker_source_sha256'] = sha(checker_source.read_bytes())
        runtime_receipt = runtime.parent.parent / 'runtime-receipt.json'
        if runtime_receipt.exists():
            receipt['runtime']['provision_receipt'] = json.loads(runtime_receipt.read_text())
            receipt['runtime']['provision_receipt_sha256'] = sha(runtime_receipt.read_bytes())
        source_bytes = {}
        source_locations = {}
        for item in plan['modules']:
            rel = item['path']
            local_source = (repo / item.get('source_path', rel)).resolve()
            repository_path = item.get('repository_path', rel)
            data = local_source.read_bytes()
            if sha(data) != item['sha256']:
                raise RuntimeError(f'source changed since plan: {rel}')
            canonical = run('git-source-' + item['short_name'],
                ['git', 'show', plan['published_input_commit'] + ':' + repository_path], cwd=repo)
            if canonical != data:
                raise RuntimeError(f'working source differs from published commit: {rel}')
            if item.get('original_source_commit'):
                original = run('git-original-' + item['short_name'],
                    ['git', 'show', item['original_source_commit'] + ':' + repository_path], cwd=repo)
                if original != data:
                    raise RuntimeError('original dependency bytes changed: ' + repository_path)
            tokens = uncomment(data.decode())
            forbidden = re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', tokens)
            if forbidden:
                raise RuntimeError(f'forbidden declaration/proof mechanism in {rel}: {forbidden}')
            allowed_imports = set(plan['trusted_imports']) | {m['module'] for m in plan['modules']}
            imports = re.findall(r'^import\s+(\S+)', tokens, re.M)
            if not imports or not set(imports) <= allowed_imports:
                raise RuntimeError(f'unexpected imports in {rel}: {imports}')
            dest = root / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            source_bytes[rel] = data
            source_locations[rel] = local_source
            receipt['sources'].append({**item, 'bytes': len(data), 'imports': imports,
                'forbidden_token_scan': [], 'matches_published_commit': True})
        receipt['trusted_imports'] = plan['trusted_imports']
        manifest_file = args.plan.parent / 'dependency-manifest.json'
        if sha(manifest_file.read_bytes()) != plan['dependency_manifest_sha256']:
            raise RuntimeError('dependency manifest changed since plan')
        receipt['dependency_manifest_sha256'] = plan['dependency_manifest_sha256']
        flags = ['-j1', '-DElab.async=false', '-DwarningAsError=true']
        for item in plan['modules']:
            src = Path(item['path'])
            obj = src.with_suffix('.olean')
            run('compile-' + item['short_name'],
                [runtime / 'lean', *flags, '-o', obj, src], clean=True)
            item_receipt = next(s for s in receipt['sources'] if s['path'] == item['path'])
            item_receipt['objects'] = []
            for file in sorted((root / src.parent).glob(src.stem + '.olean*')):
                item_receipt['objects'].append({'path': str(file.relative_to(root)),
                    'sha256': sha(file.read_bytes()), 'bytes': file.stat().st_size})
            run('kernel-' + item['short_name'],
                [runtime / 'leanchecker', '-v', item['module']],
                expected_stdout='replaying ' + item['module'] + '\n')
        audit_path = args.plan.parent / plan['type_audit']['path']
        audit = audit_path.read_bytes()
        if sha(audit) != plan['type_audit']['sha256']:
            raise RuntimeError('explicit expected type audit changed')
        (root / 'TypeAudit.lean').write_bytes(audit)
        stdout = run('types-and-axioms', [runtime / 'lean', *flags, '-o', 'TypeAudit.olean', 'TypeAudit.lean']).decode()
        pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)
        found = {}
        for match in pattern.finditer(stdout):
            name, content = match.groups()
            if name in found: raise RuntimeError('duplicate axiom report: ' + name)
            names = [x.strip() for x in (content or '').split(',') if x.strip()]
            if not set(names) <= set(plan['allowed_axioms']):
                raise RuntimeError('unapproved axiom dependency for ' + name + ': ' + str(names))
            found[name] = names
        if set(found) != set(plan['audited_declarations']):
            raise RuntimeError('axiom report declarations missing or extra')
        if pattern.sub('', stdout).strip():
            raise RuntimeError('unexpected diagnostic in type/axiom audit')
        receipt['axioms'] = found
        receipt['type_audit'] = {**plan['type_audit'], 'explicit_expected_types_passed': True,
            'declarations_audited': len(found)}
        run('kernel-type-audit', [runtime / 'leanchecker', '-v', 'TypeAudit'],
            expected_stdout='replaying TypeAudit\n')
        for rel, data in source_bytes.items():
            if source_locations[rel].read_bytes() != data:
                raise RuntimeError('source changed during verification: ' + rel)
        receipt['source_stability_at_end'] = True
        receipt['status'] = 'VERIFIED_STANDALONE_LEAN_KERNEL_COMPONENTS'
        receipt['limitations'] = [
            'This verifies the research forest bridge and its original dependency modules, not Erdos 1052 or a registered upstream leaf.',
            'The unchanged upstream stock checker was not run; no Mathlib is imported by these modules.',
            'Standard shipped Init/Std declarations are trusted; each owned/reused module is freshly compiled and kernel-replayed separately.',
        ]
        print('VERIFIED_STANDALONE_LEAN_KERNEL_COMPONENTS', flush=True)
    except Exception as exc:
        receipt['status'] = 'FAILED'
        receipt['failure'] = repr(exc)
        print(str(exc), file=sys.stderr, flush=True)
    finally:
        receipt['finished_utc'] = utc()
        json_write(output / 'receipt.json', receipt)
    return 0 if receipt['status'] == 'VERIFIED_STANDALONE_LEAN_KERNEL_COMPONENTS' else 1

if __name__ == '__main__':
    raise SystemExit(main())
