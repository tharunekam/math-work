"""Re-audit immutable Git sources, Lean products and axiom stdout in a CI archive."""
import argparse
import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path
from zipfile import ZipFile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: "
                    r"\[([\w.]+(?:,\s*[\w.]+)*)\])[ \t]*$", re.M)
PINS = {
    'formal_conjectures_pin': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_pin': '0df444a360eaa60ab8c11dca51a86af692955474',
    'lean_binary_sha256': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550',
    'lake_manifest_sha256': 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_reader(repo, commit, root):
    def read(path):
        return subprocess.check_output(
            ['git', '--git-dir', str(repo), 'show', f'{commit}:{root}/{path}'])
    return read


def require(condition, description):
    if not condition:
        raise ValueError(description)


def replay(args):
    read = source_reader(args.repo, args.commit, args.root.rstrip('/'))
    archive = args.archive.read_bytes()
    require(len(archive) == args.size and sha(archive) == args.sha256, 'archive integrity')
    runner = ast.parse(read('ci/check_research.py').decode())
    expression = next(node.value for node in runner.body if isinstance(node, ast.Assign)
                      and any(isinstance(t, ast.Name) and t.id == 'source_paths' for t in node.targets))
    if isinstance(expression, ast.List):
        sources = ast.literal_eval(expression)
    else:
        sources = read('ci/research-modules.txt').decode().splitlines()
    known = {Path(path).stem: path for path in sources}
    require(len(known) == len(sources), 'duplicate source module')
    with ZipFile(args.archive) as zipped:
        require(len(zipped.namelist()) == len(set(zipped.namelist())), 'duplicate archive member')
        receipt = zipped.read('RESEARCH_KERNEL_RECEIPT.json')
        d = json.loads(receipt)
        require(d['evidence_commit'] == args.commit and str(d['workflow_run_id']) == args.run,
                'incorrect source identity')
        require(all(d.get(k) == v for k, v in PINS.items()), 'toolchain mismatch')
        require('4.33.1' in d['lean_version'] and 'x86_64' in d['lean_version'], 'Lean version')
        steps = {Path(s['source']).stem: s for s in d['steps']}
        require(len(steps) == len(d['steps']), 'duplicate compiler step')
        guard = args.guard or d.get('audited_guard', 'ResearchGuard')
        auxiliary = {'VerifiedCoreGuard': 'verified_core', 'VerifiedNextGuard': 'verified_next',
                     'VerifiedConstructionGuard': 'verified_construction', 'VerifiedTransportGuard': 'verified_transport',
                     'VerifiedDoublingGuard': 'verified_doubling', 'VerifiedCountGuard': 'verified_count',
                     'VerifiedElementarySingerGuard': 'verified_elementary_singer'}
        if guard in auxiliary:
            steps[guard] = d[auxiliary[guard]]['step']
        else:
            require(guard == d.get('audited_guard', 'ResearchGuard'), 'guard absent from run')
        known[guard] = 'ci/' + guard + '.lean'
        seen, pending, source_data = set(), [guard], {}
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            blob = read(known[module])
            source_data[module] = blob
            imports = re.findall(r'^import (\w+)$', blob.decode(), re.M)
            if module == guard:
                require(set(imports) <= known.keys(), 'unregistered direct guard imports')
            else:
                require(not re.search(rb'\b(sorry|admit|axiom|unsafe|partial|native_decide|sorryAx)\b', blob),
                        f'forbidden source in {module}')
            pending.extend(n for n in imports if n in known and n not in seen)
        if guard == 'ResearchGuard':
            require(set(known) == seen, 'full guard omits source')
        for module in sorted(seen):
            s = steps[module]
            require(s['exit_code'] == 0 and s['source_sha256'] == sha(source_data[module]), module)
            log = zipped.read(s['log'])
            require(sha(log) == s['log_sha256'], f'log integrity: {module}')
            olean = 'lib/lean/' + module + '.olean'
            require(sha(zipped.read(olean)) == s['olean_sha256'], f'olean integrity: {module}')
            require(module == guard or not log, f'unexpected compiler output: {module}')
            require(Path(s['command'][0]).name == 'lean' and s['command'][-1] == s['source'] and
                    s['command'][-3] == '-o' and Path(s['command'][-2]).name == module + '.olean',
                    f'compiler command: {module}')
        output = zipped.read(steps[guard]['log']).decode()
        expected = re.findall(r'^#print axioms (\S+)$', source_data[guard].decode(), re.M)
        matches = list(REPORT.finditer(output))
        require(REPORT.sub('', output).strip() == '', 'extraneous guard output')
        names = [m[1] for m in matches]
        require(len(expected) == len(set(expected)) and sorted(names) == sorted(expected), 'guard coverage')
        for m in matches:
            if m[2]:
                require({a.strip() for a in m[2].split(',')} <= ALLOWED, 'unapproved axiom ' + m[1])
        return {'run': args.run, 'job': args.job, 'artifact_id': args.artifact_id, 'commit': args.commit,
                'archive_sha256': args.sha256, 'archive_bytes': args.size, 'receipt_sha256': sha(receipt),
                'lean_version': d['lean_version'], **PINS, 'guard': guard, 'declarations': names,
                'axiom_free': [m[1] for m in matches if m[2] is None],
                'verified_transitive_source_modules': sorted(seen - {guard}),
                'verified_guard': True, 'overall_workflow_conclusion': args.conclusion,
                'original_erdos30_proved': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ['repo', 'archive']:
        parser.add_argument('--' + flag, type=Path, required=True)
    for flag in ['root', 'run', 'job', 'artifact-id', 'commit', 'sha256', 'conclusion']:
        parser.add_argument('--' + flag, required=True)
    parser.add_argument('--size', required=True, type=int)
    parser.add_argument('--guard')
    print(json.dumps(replay(parser.parse_args()), indent=2))
