"""Check all elementary transfers on the registered Vega graph using source-bound Lean modules."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile


ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
CONTROL = ROOT / 'control' / WORKER
HERE = CONTROL / 'notes/vega-uniform/coordinate-transfers'
ORIGINAL = ROOT / 'evidence' / WORKER
OUT = ROOT / 'elementary-verdict'
FORMAL = ROOT / 'formal'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def restore_module(archive, row, source, detail):
    name = row['module']
    code, obj, log = (archive.read(name + suffix) for suffix in ('.lean', '.olean', '.log'))
    assert source.read_bytes() == code and digest(code) == row['sha256']
    assert detail['exit'] == 0 and detail['source_sha256'] == row['sha256']
    assert detail['olean_sha256'] == digest(obj) and detail['stdout_sha256'] == digest(log)
    if 'olean' in row:
        assert row['olean'] == digest(obj) and row['log'] == digest(log)
    assert obj and all(set(ax) <= {'propext', 'Classical.choice', 'Quot.sound'}
                       for ax in detail['axioms'].values())
    for suffix, blob in (('.lean', code), ('.olean', obj)):
        (FORMAL / (name + suffix)).write_bytes(blob)
    return detail


def mathlib_imports(env, revision):
    modules = ['Mathlib.Algebra.BigOperators.Fin', 'Mathlib.Tactic.FieldSimp', 'Mathlib.Tactic.NormNum']
    roots = [Path(p) if Path(p).is_absolute() else FORMAL / p for p in env['LEAN_PATH'].split(':') if p]
    missing = [m for m in modules if not any((r / (m.replace('.', '/') + '.olean')).is_file() for r in roots)]
    if not missing:
        return []
    checkout = ROOT / 'supplement'
    checkout.mkdir()
    for args in (['git', 'init', '-q'], ['git', 'fetch', '-q', '--depth=1',
        'https://github.com/leanprover-community/mathlib4.git', revision],
        ['git', 'checkout', '-q', '--detach', 'FETCH_HEAD']):
        subprocess.run(args, cwd=checkout, check=True)
    assert subprocess.check_output(['git','rev-parse','HEAD'], cwd=checkout, text=True).strip() == revision
    subprocess.run(['lake','exe','cache','get',*missing], cwd=checkout, check=True)
    extra = subprocess.check_output(['lake','env','printenv','LEAN_PATH'], cwd=checkout, text=True).strip()
    for raw in extra.split(':'):
        if not raw:
            continue
        source = (checkout / raw).resolve()
        if not source.is_dir():
            continue
        for namespace in source.iterdir():
            if not namespace.is_dir():
                continue
            target = next((r / namespace.name for r in roots if (r / namespace.name).is_dir()), None)
            if target:
                for file in namespace.rglob('*'):
                    if file.is_file():
                        out = target / file.relative_to(namespace)
                        if not out.exists():
                            out.parent.mkdir(parents=True, exist_ok=True)
                            out.symlink_to(file)
        env['LEAN_PATH'] += ':' + str(source)
    return missing


def main():
    OUT.mkdir()
    req = json.loads((HERE / 'request.json').read_bytes())
    expected = json.loads((HERE / 'exact-arithmetic.json').read_bytes())
    actual = json.loads(subprocess.check_output(['node', str(HERE / 'replay.mjs')], text=True))
    assert actual == expected
    (OUT / 'exact-arithmetic.json').write_text(json.dumps(actual, indent=2) + '\n')
    frontier = load('vega_frontier', ORIGINAL / 'notes/vega-deletions/frontier/check_frontier.py')
    integrated = load('vega_integrated', ORIGINAL / 'release/final/integrated.py')
    assert frontier.sha(Path(integrated.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert req['mathlib'] == integrated.MATHLIB and req['formal'] == integrated.FORMAL_REV
    assert (frontier.COMMON, frontier.COMMON_SHA, frontier.BRIDGE) == (
        req['common']['artifact'], req['common']['sha256'], req['common']['bridge_olean'])
    frontier.OUT = OUT
    env = frontier.restore_runtime(integrated)
    assert frontier.sha(FORMAL / 'H1Bridge.lean') == '779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
    missing = mathlib_imports(env, req['mathlib'])
    origin = req['reuse']
    art = integrated.api('/actions/artifacts/' + str(origin['artifact']))
    assert art['workflow_run']['id'] == origin['run'] and art['workflow_run']['head_sha'] == origin['head']
    assert art['digest'] == 'sha256:' + origin['sha256'] and art['name'] == origin['name']
    archive = ROOT / 'verified-original-support.zip'
    integrated.get_zip(art, archive)
    assert frontier.sha(archive) == origin['sha256']
    restored = {}
    with zipfile.ZipFile(archive) as reader:
        assert reader.testzip() is None
        for row in origin['modules']:
            name = row['module']
            detail = json.loads(reader.read(name + '.json'))
            restored[name] = restore_module(reader, row, CONTROL / row['source'], detail)
    related = req['related_ball']
    recent = integrated.api('/actions/runs/' + str(related['run']) + '/artifacts')
    reusable = [a for a in recent['artifacts'] if not a['expired']
                and a['name'] == 'w113-original-uniform-ball-' + related['head']
                and a['workflow_run']['id'] == related['run'] and a['workflow_run']['head_sha'] == related['head']]
    if reusable:
        artifact = reusable[0]
        second = ROOT / 'related-uniform-ball.zip'
        integrated.get_zip(artifact, second)
        assert 'sha256:' + frontier.sha(second) == artifact['digest']
        row = next(r for r in req['compile'] if r['module'] == 'BallRealBounds')
        with zipfile.ZipFile(second) as reader:
            if 'BallRealBounds.olean' in reader.namelist():
                restored['BallRealBounds'] = restore_module(reader, row, CONTROL / row['source'],
                                                         json.loads(reader.read('BallRealBounds.json')))
    succeeded = {}
    for row in req['compile']:
        name = row['module']
        source = CONTROL / row['source']
        assert frontier.sha(source) == row['sha256'] and source.name == name + '.lean'
        if name in restored:
            assert set(row['theorems']) <= restored[name]['axioms'].keys()
            continue
        shutil.copyfile(source, FORMAL / source.name)
        succeeded[name] = frontier.compile_module(env, name, row['theorems'])
        shutil.copyfile(FORMAL / (name + '.olean'), OUT / (name + '.olean'))
    assert set((req['theorem'], req['tube'])) <= succeeded['SingleTransferReal']['axioms'].keys()
    frontier.record('accepted.json', {'scope':req['theorem'], 'tube':req['tube'], 'native_exit':0,
        'source_commit':os.environ['GITHUB_SHA'], 'support_from':origin['artifact'],
        'reused':restored, 'compiled':succeeded, 'additional_mathlib_modules':missing})


if __name__ == '__main__':
    main()
