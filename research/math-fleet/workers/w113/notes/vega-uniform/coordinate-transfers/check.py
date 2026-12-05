"""Check all elementary transfers on the registered Vega graph using source-bound Lean modules."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time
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



def trace(log,names,claims):
    text=log.decode()
    assert set(names)==set(claims) and 'sorryAx' not in text
    for n in names:
        match=re.search(re.escape(n)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S)
        assert match,n
        axs=sorted(k.strip() for k in (match[1] or '').split(',') if k.strip())
        assert axs==sorted(claims[n]) and set(axs)<={'propext','Classical.choice','Quot.sound'}

def recover_previous(it,req):
    """Retain the original failed run and authenticate its successful finite kernel."""
    failed=req['previous']
    assert (failed['run'],failed['attempt'],failed['job'],failed['artifact'])==(
        47548861831,1,145763652285,15951571150)
    run=it.api('/actions/runs/'+str(failed['run']))
    assert (run['status'],run['conclusion'],run['run_attempt'],run['head_sha'],run['path'])==(
        'completed','failure',1,failed['head'],'.github/workflows/w113-elementary-transfer-rays.yml')
    j=it.api('/actions/jobs/'+str(failed['job']))
    assert j['run_id']==run['id'] and j['head_sha']==run['head_sha'] and j['conclusion']=='failure'
    art=it.api('/actions/artifacts/'+str(failed['artifact']))
    assert not art['expired'] and art['workflow_run']['id']==run['id']
    assert (art['workflow_run']['head_sha'],art['name'],art['size_in_bytes'],art['digest'])==(
        failed['head'],'w113-elementary-transfer-rays-'+failed['head'],91785,'sha256:'+failed['sha256'])
    packet=OUT/'47548861831-original.zip'
    it.get_zip(art,packet)
    data=packet.read_bytes()
    assert len(data)==91785 and digest(data)==failed['sha256']
    with zipfile.ZipFile(packet) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==8
        assert json.loads(z.read('exact-arithmetic.json'))==json.loads((HERE/'exact-arithmetic.json').read_bytes())
        er=json.loads(z.read('BallRealBounds-failed.json'))
        log=z.read('BallRealBounds.log')
        assert (er['exit'],er['source_sha256'],er['stdout_sha256'])==(1,failed['old_bounds'],digest(log))
        assert b'BallRealBounds.lean:43:13: error: unsolved goals' in log
        row=next(x for x in req['compile'] if x['module']=='SingleTransferKernel')
        detail=json.loads(z.read('SingleTransferKernel.json'))
        assert detail['command']==['lean','-j1','-DautoImplicit=false','-o','SingleTransferKernel.olean','SingleTransferKernel.lean']
        restored=restore_module(z,row,CONTROL/row['source'],detail)
        assert set(detail['axioms'])==set(row['theorems'])
        rawlog=z.read('SingleTransferKernel.log').decode()
        trace(rawlog.encode(),row['theorems'],detail['axioms'])
        for suf in ('.lean','.olean','.json','.log'):
            (OUT/('SingleTransferKernel'+suf)).write_bytes(z.read('SingleTransferKernel'+suf))
        (OUT/'original-BallRealBounds.log').write_bytes(log)
    receipt={'original':failed,'status':'partial','finite_kernel':restored,'first_failure':er,
        'finite_theorems':row['theorems'],'original_blob':hashlib.sha1(
        b'blob '+str(len(data)).encode()+bytes(1)+data).hexdigest()}
    (OUT/'original-readback.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    return restored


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
    restored['SingleTransferKernel']=recover_previous(integrated,req)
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
            if 'BallRealBounds.olean' in reader.namelist() and digest(reader.read('BallRealBounds.lean'))==row['sha256']:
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



def seal_previous():
    """Durably register only the first native run's immutable mathematical evidence."""
    record=OUT/'original-readback.json'
    receipt=json.loads(record.read_bytes())
    assert receipt['original']['artifact']==15951571150 and receipt['status']=='partial'
    packet=OUT/'47548861831-original.zip'
    assert digest(packet.read_bytes())=='67e30062b757b201da446299bc2239c5626a4d3e48cd665b9538090aef0fd9d1'
    items=[packet,record,OUT/'original-BallRealBounds.log']
    prefix='research/math-fleet/workers/w113/checks/original-elementary-transfers/47548861831/'
    branch='research/math-fleet/w113'
    def api(path,data=None,method='POST'):
        args=['gh','api','repos/tharunekam/math-work/'+path]
        if data is not None: args+=['--method',method,'--input','-']
        return json.loads(subprocess.check_output(args,input=None if data is None else json.dumps(data).encode()))
    entries=[]
    for item in items:
        raw=item.read_bytes()
        blob=api('git/blobs',{'encoding':'base64','content':base64.b64encode(raw).decode()})['sha']
        assert blob==hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes(1)+raw).hexdigest()
        entries.append({'path':prefix+item.name,'sha':blob,'mode':'100644','type':'blob'})
    for _ in range(12):
        prior=api('git/ref/heads/'+branch)['object']['sha']
        original=api('git/commits/'+prior)['tree']['sha']
        checking=subprocess.run(['gh','api','repos/tharunekam/math-work/contents/'+prefix.rstrip('/')+'?ref='+prior],
            capture_output=True)
        if checking.returncode:
            assert b'404' in checking.stderr,checking.stderr
        else:
            existing={row['path']:row['sha'] for row in json.loads(checking.stdout)}
            assert all(row['path'] not in existing or row['sha']==existing[row['path']] for row in entries)
        tree=api('git/trees',{'base_tree':original,'tree':entries})['sha']
        if tree==original:
            print('ELEMENTARY_READBACK_COMMIT',prior,flush=True)
            return
        commit=api('git/commits',{'tree':tree,'parents':[prior],
            'message':'Retain the original 156-transfer kernel and failed real-sum diagnostic'})['sha']
        try:
            api('git/refs/heads/'+branch,{'sha':commit,'force':False},'PATCH')
            print('ELEMENTARY_READBACK_COMMIT',commit,flush=True)
            return
        except subprocess.CalledProcessError:
            if api('git/ref/heads/'+branch)['object']['sha']==prior:raise
            time.sleep(2)
    raise RuntimeError('competing work-branch updates during exact readback')


if __name__ == '__main__':
    if sys.argv[1:]==['seal']:
        seal_previous()
    else:
        main()
