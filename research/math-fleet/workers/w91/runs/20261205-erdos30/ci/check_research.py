#!/usr/bin/env python3
"""Check exact research lemmas in an isolated runner. Not the OMA checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument('--fc', required=True, type=Path)
parser.add_argument('--lean', required=True, type=Path)
parser.add_argument('--results', required=True, type=Path)
scope = parser.add_mutually_exclusive_group()
for flag, name in [('--dyadic','VerifiedDyadicGuard'), ('--rulers','VerifiedRulerGuard'), ('--spectral','VerifiedSpacingGuard'), ('--phases','VerifiedPhaseRowsGuard'),
                   ('--phase-rectangles','VerifiedPhaseRectangleGuard'), ('--phase-crops','VerifiedPhaseCropsGuard')]:
    scope.add_argument(flag, dest='guard', action='store_const', const=name)
parser.set_defaults(guard='ResearchGuard')
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
fc, lean, results = args.fc.resolve(), args.lean.resolve(), args.results.resolve()
results.mkdir(parents=True, exist_ok=True)
out = results / 'lib' / 'lean'
out.mkdir(parents=True, exist_ok=True)
pin = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
actual_pin = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
if actual_pin != pin:
    raise SystemExit('Formal Conjectures pin mismatch')
version = subprocess.check_output([str(lean), '--version'], text=True).strip()
if '4.33.1' not in version:
    raise SystemExit('Lean version mismatch')
mathlib_pin = '0df444a360eaa60ab8c11dca51a86af692955474'
actual_mathlib = subprocess.check_output(
    ['git', '-C', str(fc / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip()
if actual_mathlib != mathlib_pin:
    raise SystemExit('Mathlib pin mismatch')
scope_manifest = {
    'VerifiedPhaseRectangleGuard': 'phase-rectangle-modules.txt',
    'VerifiedPhaseCropsGuard': 'phase-crop-modules.txt',
}.get(args.guard, 'research-modules.txt')
source_paths = (root / 'ci' / scope_manifest).read_text().splitlines()
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(out), str(fc / '.lake/build/lib/lean')] + [str(p / '.lake/build/lib/lean')
    for p in sorted((fc / '.lake/packages').iterdir()) if p.is_dir()])
env['LEAN_NUM_THREADS'] = '1'
def host_memory_mib():
    mib = 1024 ** 2
    limits = [os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES') // mib]
    for path in ['/sys/fs/cgroup/memory.max', '/sys/fs/cgroup/memory/memory.limit_in_bytes']:
        candidate = Path(path)
        if candidate.is_file():
            value = candidate.read_text().strip()
            if value.isdecimal():
                limits.append(int(value) // mib)
    return min(limits)

available_memory = host_memory_mib()
large_module_memory = min(12288, max(256, available_memory - max(1024, available_memory // 6)))

receipt = {
    'host_or_cgroup_limit_MiB': available_memory,
    'lindstrom_limit_MiB': large_module_memory,
    'singer_707_limit_MiB': large_module_memory,
    'scope': 'Finite Sidon constructions, cyclic interval and character bounds, and polynomial moment identities. Each declaration in ResearchGuard is audited on a successful run. The asymptotic Erdős 30 theorem remains open.',
    'audited_guard': args.guard,
    'official_oma_verdict': None,
    'full_target_proved': False,
    'formal_conjectures_pin': actual_pin,
    'lean_version': version,
    'mathlib_pin': actual_mathlib,
    'lake_manifest_sha256': hashlib.sha256((fc / 'lake-manifest.json').read_bytes()).hexdigest(),
    'lean_binary_sha256': hashlib.sha256(lean.read_bytes()).hexdigest(),
    'evidence_commit': os.environ.get('GITHUB_SHA'),
    'workflow_run_id': os.environ.get('GITHUB_RUN_ID'),
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'steps': [],
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save():
    (results / 'RESEARCH_KERNEL_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')

def compile_source(source, package_root, module):
    dest = out.joinpath(*module.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    memory_mib = large_module_memory if 'Lindstrom' in module or module == 'UpstreamSinger707' else 6144
    command = [str(lean), '-j1', '-M' + str(memory_mib), '--root=' + str(package_root),
               '-o', str(dest), str(source)]
    started = time.monotonic()
    try:
        p = subprocess.run(command, cwd=package_root, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900 if module.startswith('RokickiDogon') or module == 'DyadicPrimeBlocks' else 240)
        text, code = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        text = (e.stdout or b'')
        if isinstance(text, bytes):
            text = text.decode(errors='replace')
        text += '\nCHECKER_TIMEOUT\n'
        code = 124
    log = results / (module.replace('.', '_') + '.log')
    log.write_text(text)
    record = {'source': str(source), 'source_sha256': sha(source),
              'command': command, 'exit_code': code,
              'seconds': time.monotonic() - started,
              'log': log.name, 'log_sha256': sha(log)}
    if source.parent != root / 'ci':
        record['clean_source_output'] = (text == '')
    if code == 0:
        record['olean_sha256'] = sha(dest)
    receipt['steps'].append(record)
    save()
    print(json.dumps(record), flush=True)
    print(text, flush=True)
    return code == 0 and record.get('clean_source_output', True)

modules = [(root / path, (root / path).parent, Path(path).stem) for path in source_paths]
modules.append((root / 'ci/ResearchGuard.lean', root / 'ci', 'ResearchGuard'))

guard_name = receipt['audited_guard']
if args.guard != 'ResearchGuard':
    by_name = {name: (source, package_root, name) for source, package_root, name in modules}
    guard_file = root / 'ci' / (guard_name + '.lean')
    def imports(source):
        return set(re.findall(r'^import (\w+)$', source.read_text(), re.M))
    required = set()
    pending = imports(guard_file)
    while pending:
        name = pending.pop()
        if name not in required:
            required.add(name)
            pending.update((imports(by_name[name][0]) & by_name.keys()) - required)
    modules = [row for row in modules if row[2] in required]
    modules.append((guard_file, root / 'ci', guard_name))

for source, _, module in modules:
    if source.parent != root / 'ci' and re.search(
            r'\b(?:sorry|admit|axiom|unsafe|partial|native_decide|sorryAx)\b', source.read_text()):
        raise SystemExit('Forbidden source token in ' + module)

ok = True
save()
for source, package_root, module in modules:
    if module == args.guard and not ok:
        continue
    if not compile_source(source, package_root, module):
        ok = False

def audit_guard(module):
    guard_text = (results / (module + '.log')).read_text()
    report_pattern = re.compile(
        r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: "
        r"\[([\w.]+(?:,\s*[\w.]+)*)\])[ \t]*$", re.M)
    matches = list(report_pattern.finditer(guard_text))
    reports = [(m[1], m[2]) for m in matches if m[2] is not None]
    empty = [m[1] for m in matches if m[2] is None]
    guard_file = root / 'ci' / (module + '.lean')
    expected = re.findall(r'^#print axioms (.+)$', guard_file.read_text(), re.M)
    found = {m[1] for m in matches}
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    unexpected = {a.strip() for _, names in reports for a in names.split(',')
                  if a.strip() not in allowed}
    extra_output = report_pattern.sub('', guard_text).strip().splitlines()
    unique = len(matches) == len(found) and len(expected) == len(set(expected))
    details = {'axiom_reports': reports, 'axiom_free': empty, 'extra_output': extra_output,
               'duplicate_reports_or_requests': not unique,
               'missing_axiom_reports': sorted(set(expected) - found),
               'unexpected_axioms': sorted(unexpected)}
    return set(expected) == found and unique and not unexpected and not extra_output, details

if ok:
    ok, audit = audit_guard(args.guard)
    receipt.update(audit)

for guard_name, receipt_key in [('VerifiedCoreGuard', 'verified_core'), ('VerifiedNextGuard', 'verified_next'), ('VerifiedConstructionGuard', 'verified_construction'), ('VerifiedTransportGuard', 'verified_transport'),
                               ('VerifiedDoublingGuard', 'verified_doubling'), ('VerifiedCountGuard', 'verified_count'),
                               ('VerifiedElementarySingerGuard', 'verified_elementary_singer')]:
    source = root / 'ci' / (guard_name + '.lean')
    imports = set(re.findall(r'^import (\w+)$', source.read_text(), re.M))
    passed = {Path(step['source']).stem for step in receipt['steps'] if step['exit_code'] == 0 and step.get('clean_source_output', True)}
    if imports <= passed:
        guard_ok = compile_source(source, root / 'ci', guard_name)
        step = receipt['steps'].pop()
        details = {}
        if guard_ok:
            guard_ok, details = audit_guard(guard_name)
        receipt[receipt_key] = {'succeeded': guard_ok, 'step': step,
                                'modules': sorted(imports), **details}
        ok = ok and guard_ok

receipt['kernel_commands_and_axiom_audit_succeeded'] = ok
receipt['completed_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
save()
sys.exit(0 if ok else 1)
