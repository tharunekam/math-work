"""Check the finite B3 quartic and scalar modules under the exact upstream Lean kernel."""
from collections import OrderedDict
from hashlib import sha256, sha1
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from depth16_global_optimize import push_file
from depth15_hosted import PROBLEM, RECEIPTS

TARGETS = ('EndpointTripleMomentNumerics', 'PairKernelSeries', 'UnitCubicSeparation',
           'FiniteUnitCubicHorizon', 'QuarterCubicPrice', 'RmsCubicPrice',
           'FifteenFourteenthsPrice', 'AdditiveGrid2048', 'AdditiveGrid1000')
IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)', re.M)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def dependencies(targets=TARGETS):
    """Resolve only core and the research branch's own explicit sources."""
    result = OrderedDict()
    visiting = set()

    def add(module):
        if module in result:
            return
        if module in visiting:
            raise RuntimeError(f'cyclic local import through {module}')
        visiting.add(module)
        candidates = [folder / (module + '.lean') for folder in (PROBLEM, PROBLEM / 'finite-packing', PROBLEM / 'extremal-kernel', PROBLEM / 'power-kernel', PROBLEM / 'rank12-closed-280')]
        source = next((p for p in candidates if p.is_file()), None)
        if source is None:
            raise FileNotFoundError(f'missing local module {module}')
        names = [name for name in IMPORT.findall(source.read_text())
                 if name.split('.')[0] not in {'Init', 'Lean', 'Std'}]
        for name in names:
            add(name)
        visiting.remove(module)
        result[module] = (source, names)

    for module in targets:
        add(module)
    return result


DATA_MODULE = re.compile(r'AdditiveGrid1000Pairs(\d{3})$')
AUDIT_REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])", re.M)


def audited_source(module, data):
    """Append explicit read-only axiom reports to the known data-only modules."""
    source = data.decode('utf-8')
    if '#print axioms' in source:
        return data, ()
    match = DATA_MODULE.fullmatch(module)
    if module == 'QuarterGridDefinitions':
        namespace = 'Erdos41.QuarterGeometricScalar'
        expected = ['A', 'B', 'J', 'M', 'E', 'shift', 'safe', 'term', 'Z', 'low', 'high']
    elif match:
        first = int(match.group(1))
        if first % 56 != 0 or first >= 695:
            raise RuntimeError(f'unrecognized data range in {module}')
        namespace = 'Erdos41.' + module
        expected = [f'row{i}' for i in range(first, min(first+56, 695))] + ['read']
    else:
        return data, ()
    namespaces = re.findall(r'^namespace\s+([A-Za-z0-9_.]+)\s*$', source, re.M)
    definitions = re.findall(r"^(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b", source, re.M)
    if (namespaces != [namespace] or definitions != expected
            or not re.search(r'^end\s+' + re.escape(namespace) + r'\s*$', source, re.M)
            or re.search(r'\b(?:sorry|admit|axiom|unsafe|opaque)\b', source)
            or re.search(r'^\s*(?:theorem|lemma|private|noncomputable)\b', source, re.M)):
        raise RuntimeError(f'unexpected declarations in definition-only audit module {module}')
    names = tuple(namespace + '.' + name for name in expected)
    extra = '\n' + ''.join('#print axioms ' + name + '\n' for name in names)
    return data + extra.encode('utf-8'), names


def previously_checked(record, source, requires):
    return bool(record and record.get('validated') is True
                and record.get('exit_status') == 0
                and record.get('source_sha256') == sha256(source.read_bytes()).hexdigest()
                and record.get('source_path') == str(source)
                and record.get('requires') == requires
                and record.get('olean_bytes', 0) > 0
                and set(record.get('axioms', ())) <= ALLOWED
                and AUDIT_REPORT.search(record.get('stdout', ''))
                and not re.search(r'warning:|error:|sorryAx', record.get('stdout', '')))


def resume_targets(targets, version, prior_path, expected_blob):
    raw = prior_path.read_bytes()
    actual_blob = sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()
    if actual_blob != expected_blob:
        raise RuntimeError('prior quartic receipt failed immutable Git-blob check')
    prior = json.loads(raw)
    if prior.get('lean_version') != version:
        raise RuntimeError('prior quartic receipt uses a different Lean kernel')
    old = {r['module']: r for r in prior['modules']}
    reused, needed = {}, []
    for target in targets:
        closure = dependencies((target,))
        if all(previously_checked(old.get(module), source, requires)
               for module, (source, requires) in closure.items()):
            reused[target] = list(closure)
        else:
            needed.append(target)
    return tuple(needed), reused, {'path': str(prior_path), 'git_blob': actual_blob,
                                    'sha256': sha256(raw).hexdigest(),
                                    'source_commit': prior['source_commit'],
                                    'workflow': prior['workflow']}


def main(targets=TARGETS, receipt_prefix='primitive-quartic-hosted', title='finite quartic',
         resume_receipt=None, resume_blob=None):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise RuntimeError(f'unexpected Lean kernel: {version}')
    requested = tuple(targets)
    reused, prior = {}, None
    if resume_receipt is not None:
        targets, reused, prior = resume_targets(requested, version, resume_receipt, resume_blob)
        print(f'Reusing verified unchanged target closures: {list(reused)}; compiling: {list(targets)}', flush=True)
    modules = dependencies(targets)
    run_id = os.environ['GITHUB_RUN_ID']
    receipt = {'source_commit': revision, 'lean_version': version,
               'workflow': f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{run_id}',
               'targets': list(requested), 'newly_compiled_targets': list(targets),
               'reused_targets': reused, 'reuse_receipt': prior, 'lean_path': '.', 'modules': []}
    passed = set()
    with tempfile.TemporaryDirectory(prefix='w48-quartic-kernel-') as tmp:
        build = Path(tmp)
        for module, (source, requires) in modules.items():
            data = source.read_bytes()
            out = {'module': module, 'source_path': str(source),
                   'source_sha256': sha256(data).hexdigest(), 'requires': requires}
            receipt['modules'].append(out)
            blocked = [u for u in requires if u not in passed]
            if blocked:
                out['blocked_imports'] = blocked
                continue
            compiled, audit_names = audited_source(module, data)
            (build / (module + '.lean')).write_bytes(compiled)
            if audit_names:
                out['compiled_source_sha256'] = sha256(compiled).hexdigest()
                out['appended_read_only_axiom_reports'] = list(audit_names)
            command = ['lean', '-j1', '-DElab.async=false', '-o', module + '.olean', module + '.lean']
            start = time.monotonic()
            try:
                done = subprocess.run(command, cwd=build, env=dict(os.environ, LEAN_PATH='.'),
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      timeout=480)
                log, status = done.stdout, done.returncode
            except subprocess.TimeoutExpired as exc:
                raw = exc.stdout or ''
                log = raw.decode(errors='replace') if isinstance(raw, bytes) else raw
                log += '\nStopped after the eight-minute module limit.\n'
                status = 124
            print(f'{module}: exit {status}\n{log}', flush=True)
            axiom_lists = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
            names = {a.strip() for group in axiom_lists for a in group.split(',') if a.strip()}
            obj = build / (module + '.olean')
            good = (status == 0 and obj.is_file() and obj.stat().st_size > 0 and 'axioms' in log
                    and names <= ALLOWED and set(audit_names) <= set(AUDIT_REPORT.findall(log))
                    and not re.search(r'warning:|error:|sorryAx', log))
            out.update(command=command, exit_status=status, stdout=log, axioms=sorted(names),
                       olean_bytes=obj.stat().st_size if obj.is_file() else 0,
                       seconds=round(time.monotonic()-start, 3), validated=good)
            if good:
                passed.add(module)
    receipt['all_passed'] = len(passed) == len(modules)
    path = RECEIPTS / f'{receipt_prefix}-{revision[:12]}.json'
    push_file(path, receipt, f'Erdos41: record {title} kernel audits at {revision[:12]} [root sorry: 1]')
    if not receipt['all_passed']:
        raise SystemExit(1)


if __name__ == '__main__':
    # The completed e05f0cce06b4 run passed several entire closures.
    # Reuse them only if every current source and dependency is identical.
    # This corrective replay compiles the previously blocked or changed closures.
    main(resume_receipt=RECEIPTS / 'primitive-quartic-hosted-e05f0cce06b4.json',
         resume_blob='b69cb90edd537257255e8ac3b3c1807f308e4c7a')
