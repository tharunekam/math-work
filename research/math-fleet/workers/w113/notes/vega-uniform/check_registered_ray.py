"""Compile source-bound cycle-ray theorems on the registered upstream graph."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
SOURCE = ROOT / 'control' / WORKER
HERE = SOURCE / 'notes/vega-uniform'
FORMAL = ROOT / 'formal'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def complete_mathlib(env, imports):
    roots = [Path(s) if Path(s).is_absolute() else FORMAL / s
             for s in env['LEAN_PATH'].split(':') if s]
    missing = sorted({name for name in imports if name.startswith('Mathlib.')
                      and not any((p / (name.replace('.', '/') + '.olean')).is_file() for p in roots)})
    if not missing:
        return []
    target = ROOT / 'mathlib-supplement'
    target.mkdir()
    for cmd in (['git', 'init', '--quiet'], ['git', 'fetch', '--quiet', '--no-tags', '--depth=1',
        'https://github.com/leanprover-community/mathlib4.git', MATHLIB],
        ['git', 'checkout', '--quiet', '--detach', 'FETCH_HEAD']):
        subprocess.run(cmd, cwd=target, check=True)
    actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=target, text=True).strip()
    assert actual == MATHLIB
    subprocess.run(['lake', 'exe', 'cache', 'get', *missing], cwd=target, check=True)
    paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=target, text=True)
    env['LEAN_PATH'] += ':' + ':'.join(str((target / s).resolve()) for s in paths.strip().split(':') if s)
    return missing

TARGETS = {
    'sharp-ray': ('registered-ray-request.json', 'ray-verdict', 'registered-ray-source-bindings.json',
                  'accepted-sharp-ray.json', 'VegaC00Sharp.sharp_under_strict_guards',
                  'sharp value 1/50 approached within the strictly admissible all-low cell'),
    'cycle-balls': ('cycle-ball-request.json', 'cycle-ball-verdict', 'cycle-ball-source-bindings.json',
                    'accepted-cycle-balls.json', 'VegaCycleBalls.all_original_balls',
                    '66 closed L1 neighborhoods on the registered graph indexed by all induced five-cycles'),
    'cycle-tubes': ('cycle-tube-request.json', 'cycle-tube-verdict', 'cycle-tube-source-bindings.json',
                    'accepted-cycle-tubes.json', 'VegaCycleTubes.every_induced_pentagon_tube',
                    'closed L1 neighborhoods along 66 complete paths on the original weighted graph')
}

def main(target='sharp-ray'):
    request_name, folder, registry_name, result_name, theorem, scope = TARGETS[target]
    out = ROOT / folder
    out.mkdir()
    request = json.loads((HERE / request_name).read_bytes())
    it = module('regional_runtime', ROOT / 'evidence' / WORKER / 'release/final/integrated.py')
    native = module('source_checker', ROOT / 'evidence' / WORKER / 'notes/vega-deletions/frontier/check_frontier.py')
    native.OUT = out
    assert native.sha(Path(it.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert request['formal'] == it.FORMAL_REV and request['mathlib'] == MATHLIB == it.MATHLIB
    assert request['result'] == theorem
    entries = request['modules']
    names = {e['module'] for e in entries}
    root_imports = set()
    complete = set()
    for e in entries:
        name = e['module']
        src = SOURCE / e['source']
        assert src.name == name + '.lean' and native.sha(src) == e['sha256'], name
        data = src.read_text()
        imports = re.findall(r'^import\s+(\S+)\s*$', data, re.M)
        assert not any(x in names and x not in complete for x in imports), name
        root_imports.update(imports)
        complete.add(name)
    env = native.restore_runtime(it)
    assert native.sha(FORMAL/'H1Bridge.lean') == request['registered_source_sha256']
    assert native.sha(FORMAL/'H1Bridge.olean') == request['registered_object_sha256']
    runtime_claim = request['original_runtime']
    original = json.loads((out / 'runtime.json').read_bytes())
    assert original['zip'] == runtime_claim['artifact_id']
    assert original['sha256'] == runtime_claim['zip_sha256']
    assert original['runtime']['lean'].find(runtime_claim['lean_revision']) >= 0
    provenance = HERE / registry_name
    assert native.sha(provenance) == request['source_registry_sha256']
    for entry in request.get('data', []):
        assert native.sha(SOURCE / entry['source']) == entry['sha256'], entry['source']
    if target in ('cycle-balls', 'cycle-tubes'):
        family = HERE / 'cycle-envelope'
        replay = {}
        programs = [('orbit_envelopes.mjs', 'all-cycles.json'),
                    ('verify_control_table.mjs', 'all-controls.txt')] if target == 'cycle-balls' else [
                        ('certify_tube_intervals.mjs', 'tube-witnesses.json')]
        for program, expected in programs:
            dest = out / (expected + '.replayed')
            with dest.open('wb') as stream:
                subprocess.run(['node', str(family / program)], stdout=stream, check=True)
            assert native.sha(dest) == native.sha(family / expected), expected
            replay[program] = native.sha(dest)
        native.record('original-arithmetic-replay.json', replay)
    extra = complete_mathlib(env, root_imports)
    passed, errors = {}, {}
    for e in entries:
        name = e['module']
        source = SOURCE / e['source']
        imports = re.findall(r'^import\s+(\S+)\s*$', source.read_text(), re.M)
        missing = [s for s in imports if s in errors]
        if missing:
            errors[name] = {'failed_prerequisites': missing}
        else:
            try:
                shutil.copyfile(source, FORMAL / (name + '.lean'))
                passed[name] = native.compile_module(env, name, e['theorems'])
                if e['theorems'] or target == 'cycle-tubes':
                    shutil.copyfile(FORMAL / (name + '.olean'), out / (name + '.olean'))
            except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
                errors[name] = {'diagnostic': str(exc)}
        native.record('modules.json', {'accepted': passed, 'errors': errors})
    if errors:
        raise RuntimeError('native diagnostics for ' + ', '.join(errors))
    native.record(result_name, {
        'native_exit': 0, 'workflow_commit': os.environ['GITHUB_SHA'], 'theorem': request['result'],
        'registered_source_sha256': request['registered_source_sha256'],
        'registered_object_sha256': native.BRIDGE, 'runtime_artifact': native.COMMON,
        'formal': it.FORMAL_REV, 'mathlib': MATHLIB, 'supplemented': extra,
        'theorem_scope': scope,
        'modules': passed})

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('target', nargs='?', choices=TARGETS, default='sharp-ray')
    main(parser.parse_args().target)
