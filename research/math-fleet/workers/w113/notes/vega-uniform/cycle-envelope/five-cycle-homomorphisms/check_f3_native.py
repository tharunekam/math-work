"""Check the F3 defect and 27 original maps on the pinned native Windows toolchain."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

sys.stdout.reconfigure(encoding='utf-8',errors='replace')
HERE = Path(__file__).resolve().parent
WORK = Path(os.environ['GITHUB_WORKSPACE'])
ROOT = WORK / 'evidence'
OUT = Path(os.environ['RUNNER_TEMP']) / 'w113-F3'
OUT.mkdir(exist_ok=True)
REQ = json.loads((HERE / 'F3-native-request.json').read_bytes())
TRUST = {'propext','Quot.sound','Classical.choice'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def api(path):
    return subprocess.check_output(['gh','api','repos/tharunekam/math-work'+path])


def raw_readback():
    spec = REQ['recorded_outer']
    meta = json.loads(api('/actions/artifacts/'+str(spec['id'])))
    assert meta['workflow_run']['id'] == spec['run'] and meta['workflow_run']['head_sha'] == spec['head']
    assert not meta['expired'] and meta['size_in_bytes'] == spec['size'] and meta['digest'] == 'sha256:'+spec['sha256']
    raw = api('/actions/artifacts/'+str(spec['id'])+'/zip')
    assert sha(raw) == spec['sha256'] and len(raw) == spec['size']
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        paths = [p for p in archive.namelist() if not p.endswith('/')]
        assert len(paths) == len(set(paths)) and len(paths) == 33
        assert archive.testzip() is None
        prefix = 'research/math-fleet/workers/w113/checks/'
        entries = []
        original = None
        for path in sorted(paths):
            assert path.startswith(prefix) and '..' not in path.split('/')
            data = archive.read(path)
            if path.endswith('/15951125555.zip'):
                original = data
            # The original publisher supplied binary ZIP blobs and read_text() for its textual Git objects.
            git_data = data if path.endswith('.zip') else data.decode('utf-8').replace('\r\n','\n').replace('\r','\n').encode('utf-8')
            object_id = hashlib.sha1(b'blob '+str(len(git_data)).encode()+b'\0'+git_data).hexdigest()
            entries.append({'path':path,'mode':'100644','type':'blob','sha':object_id})
        assert original is not None
        print('ORIGINAL_481_GIT_TREE_ENTRIES',json.dumps(entries,separators=(',',':')),flush=True)
        return original


def originals():
    recovered = raw_readback()
    for spec in REQ['original_receipts']:
        meta = json.loads(api('/actions/artifacts/'+str(spec['id'])))
        assert meta['id'] == spec['id'] and meta['workflow_run']['id'] == spec['run']
        assert meta['workflow_run']['head_sha'] == spec['head'] and meta['name'] == spec['name']
        assert not meta['expired'] and meta['digest'] == 'sha256:'+spec['sha256']
        assert meta['size_in_bytes'] == spec['bytes']
        raw = recovered if spec['id'] == 15951125555 else api('/actions/artifacts/'+str(spec['id'])+'/zip')
        assert len(raw) == spec['bytes'] and sha(raw) == spec['sha256']
        dest = OUT / ('original-'+str(spec['run']))
        dest.mkdir()
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            names = z.namelist()
            assert len(names) == len(set(names))
            (dest / 'members.json').write_text(json.dumps(names,indent=2),encoding='utf-8')
            if spec['run'] == 47545933837:
                table = json.loads(z.read('modules.json'))
                record = table['accepted']['C00PrimitiveGuard']
                code = z.read('C00PrimitiveGuard.lean')
                obj = z.read('C00PrimitiveGuard.olean')
                assert sha(code) == record['source_sha256'] == REQ['graph_source_sha256']
                assert sha(obj) == record['olean_sha256'] and record['exit'] == 0
                assert sha(z.read('C00PrimitiveGuard.log')) == record['stdout_sha256']
                (OUT / 'C00PrimitiveGuard.lean').write_bytes(code)
                (OUT / 'C00PrimitiveGuard.olean').write_bytes(obj)
                (OUT / 'original-graph.json').write_text(json.dumps(record,indent=2),encoding='utf-8')
            if not REQ.get("recover_compiler_diagnostics", True):
                continue
            failed = []
            for member in names:
                if '/' in member or not member.endswith('-failed.json'):
                    continue
                name = member[:-len('-failed.json')]
                failure = json.loads(z.read(member))
                log = z.read(name+'.log')
                assert failure['exit'] != 0 and sha(log) == failure['stdout_sha256'],name
                (dest / member).write_bytes(z.read(member))
                (dest / (name+'.log')).write_bytes(log)
                if name+'.lean' in names:
                    code = z.read(name+'.lean')
                    assert sha(code) == failure['source_sha256'],name
                    (dest / (name+'.lean')).write_bytes(code)
                failed.append(name)
                print('ORIGINAL_LEAN_DIAGNOSTIC',spec['run'],name,failure['source_sha256'],flush=True)
                print(log.decode('utf-8','replace')[-12000:],flush=True)
            if 'modules.json' in names:
                (dest / 'modules.json').write_bytes(z.read('modules.json'))
            print('AUTHENTIC_ORIGINAL_ZIP',spec['id'],spec['sha256'],failed,flush=True)


def modules():
    data = {}
    for name, spec in REQ['modules'].items():
        source = (HERE / (name+'.lean')).read_bytes()
        assert len(source) == spec['bytes'] and sha(source) == spec['sha256'],name
        text = source.decode()
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',text),name
        assert re.findall(r'^#print axioms ([\w.]+)\s*$',text,re.M) == spec['targets'],name
        data[name] = source
    return data


def cache():
    imports = {d for src in modules().values() for d in re.findall(r'^import\s+(\S+)',src.decode(),re.M) if d.startswith('Mathlib.')}
    subprocess.run(['lake','exe','cache','get',*sorted(imports)],check=True)


def kernel():
    cmd = lambda *args,cwd=None: subprocess.check_output(list(args),cwd=cwd).decode().strip()
    head = cmd('git','rev-parse','HEAD',cwd=ROOT)
    mathlib = cmd('git','rev-parse','HEAD',cwd=WORK/'formal/.lake/packages/mathlib')
    formal = cmd('git','rev-parse','HEAD',cwd=WORK/'formal')
    lean = cmd('lean','--version')
    assert head == os.environ['GITHUB_SHA'] and mathlib == REQ['mathlib'] and formal == REQ['formal']
    assert 'version 4.33.1' in lean and REQ['lean'][:12] in lean
    env = dict(os.environ)
    env['LEAN_PATH'] = str(OUT)+os.pathsep+env.get('LEAN_PATH','')
    def compile(name):
        args = ['lean','-j1','-DautoImplicit=false','--root='+str(OUT),'-o',str(OUT/(name+'.olean')),str(OUT/(name+'.lean'))]
        p = subprocess.run(args,cwd=WORK/'formal',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (OUT/(name+'.log')).write_bytes(p.stdout)
        log = p.stdout.decode('utf-8','replace')
        print(name,p.returncode,log,flush=True)
        return p.returncode,log
    graph = OUT / 'C00PrimitiveGuard.olean'
    spec = json.loads((OUT/'original-graph.json').read_bytes())
    assert sha(graph.read_bytes()) == spec['olean_sha256']
    probe = OUT/'F3OriginalImportProbe.lean'
    probe.write_text('import C00PrimitiveGuard\n#check VegaC00Primitive.original_adjacency_table\n',encoding='utf-8')
    rc,_ = compile(probe.stem)
    reused = rc == 0
    if not reused:
        graph.unlink()
        assert sha((OUT/'C00PrimitiveGuard.lean').read_bytes()) == REQ['graph_source_sha256']
        rc,_ = compile('C00PrimitiveGuard')
        assert rc == 0
    receipt = {'head':head,'formal':formal,'mathlib':mathlib,'lean':lean,'original_graph_source':REQ['graph_source_sha256'],
               'original_graph_object':spec['olean_sha256'],'portable_original_object_reused':reused,'modules':{}}
    for name,src in modules().items():
        (OUT/(name+'.lean')).write_bytes(src)
        rc,log = compile(name)
        entry = {'exit':rc,'source_sha256':sha(src),'stdout_sha256':sha((OUT/(name+'.log')).read_bytes()),'axioms':{}}
        receipt['modules'][name] = entry
        if rc == 0:
            entry['olean_sha256'] = sha((OUT/(name+'.olean')).read_bytes())
            for target in REQ['modules'][name]['targets']:
                match = re.search(re.escape(target)+r"'? depends on axioms:\s*\[([^\]]*)\]",log,re.S)
                if match:
                    axs = sorted(s.strip() for s in match[1].split(',') if s.strip())
                else:
                    assert re.search(re.escape(target)+r"'? does not depend on any axioms",log),target
                    axs = []
                assert set(axs) <= TRUST,target
                entry['axioms'][target] = axs
        (OUT/'F3-native-verdict.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
        if rc:
            raise RuntimeError('Native Lean diagnostic for '+name)
    print('F3_NATIVE_RESULT',json.dumps(receipt,ensure_ascii=True),flush=True)


if __name__ == '__main__':
    {'originals':originals,'cache':cache,'kernel':kernel}[sys.argv[1]]()
