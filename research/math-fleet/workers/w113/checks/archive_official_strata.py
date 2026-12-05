"""Retain original checker outputs for the four-way reductions and finite signed-cut proofs."""
from pathlib import Path
import base64, hashlib, io, json, os, subprocess, sys, time, zipfile

repo = 'repos/tharunekam/math-work'
branch = 'research/math-fleet/w113'
base = '25c248ed94754e6a5aefc04211cdee17c6ff7b8c'
formal = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
mathlib = '0df444a360eaa60ab8c11dca51a86af692955474'

def api(path):
    return json.loads(subprocess.check_output(['gh','api',repo+path]))

def complete(run,head):
    while True:
        state=api('/actions/runs/'+str(run))
        assert state['head_sha']==head
        if state['status']=='completed':
            assert state['conclusion']=='success',(run,state['conclusion'])
            return
        time.sleep(60)

def getzip(a):
    out=subprocess.check_output(['gh','api',repo+'/actions/artifacts/'+str(a['id'])+'/zip'])
    assert 'sha256:'+hashlib.sha256(out).hexdigest()==a['digest'] and len(out)==a['size_in_bytes']
    return out

def inputs(name,head):
    path='/contents/research/math-fleet/workers/w113/release/'+name+'?ref='+head
    obj=api(path)
    return json.loads(base64.b64decode(obj['content']))

def store(path,doc):
    raw=(json.dumps(doc,indent=2)+'\n').encode()
    local=Path('receipts');local.mkdir(exist_ok=True);(local/path).write_bytes(raw)
    handle='/contents/research/math-fleet/workers/w113/checks/'+path
    wanted=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    payload=json.dumps(dict(branch=branch,message='Erdos128 H1: archive '+str(len(doc['targets']))+' accepted original-checker verdicts and full ZIPs',content=base64.b64encode(raw).decode())).encode()
    for pause in (0,1,3,9,20):
        time.sleep(pause)
        resp=subprocess.run(['gh','api','--method','PUT',repo+handle,'--input','-'],input=payload,capture_output=True)
        if resp.returncode==0:
            d=json.loads(resp.stdout);assert d['content']['sha']==wanted;print('Saved '+d['commit']['sha']);return
        other=subprocess.run(['gh','api',repo+handle+'?ref=research%2Fmath-fleet%2Fw113'],capture_output=True)
        if other.returncode==0:
            assert json.loads(other.stdout)['sha']==wanted;return
    raise ValueError('Unable to persist verified receipt')

def collect(group):
    multi=group=='twelve'
    if multi:
        head='4a6a727ed994f32c28558f67287a3b4b5a2da994';p=inputs('three-strata-verification.json',head)
        refs=[(47496754867,head,'w113-additional-strata-',True)];targets=p['test_paths']
    else:
        head='bbbe0467ba448a04fbd209a8bf9660f0f94d7961';p=inputs('C12-explicit-cut.json',head)
        refs=[(47496150116,'c7374a33989fffd825a1cb7e550a392fa22c4edb','w113-c12-physical-0-',False),(47497688121,head,'w113-c12-signed-cut-',True)];targets=p['targets']
    receipts={};archives=[]
    for run,revision,prefix,all_pass in refs:
        if all_pass:complete(run,revision)
        else:assert api('/actions/runs/'+str(run))['head_sha']==revision
        arts=api('/actions/runs/'+str(run)+'/artifacts')['artifacts']
        selected=[a for a in arts if a['name'].startswith(prefix) and a['name'].endswith(revision)]
        assert len(selected)==(3 if multi else 8 if all_pass else 1),(run,[a['name'] for a in selected])
        for a in sorted(selected,key=lambda a:a['name']):
            raw=getzip(a)
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                assert z.testzip() is None
                def read(n):return z.read(n).decode().strip()
                versions=read('versions.txt')
                assert base in versions and formal in versions and '4.33.1' in versions
                checked=read('targets.txt').splitlines() if multi else [read('target.txt')]
                manifest=json.loads(read('manifest.json'))
                for t in checked:
                    assert t in targets and t not in receipts and manifest[t]==p['files'][t]
                    pre=Path(t).stem+'/' if multi else ''
                    v=json.loads(read(pre+'verdict.json')); lint=json.loads(read(pre+'lint.json'))
                    assert v['verdict']=='accepted' and lint['ok'] and v['file']==lint['file']==t and read(pre+'exit-code.txt')=='0'
                    assert p['files'][t] in (read(pre+'source.sha256') if multi else versions)
                    receipts[t]=dict(source_sha256=p['files'][t],run=run,worker_head=revision,artifact_id=a['id'],exit=0,
                                    verdict='accepted',command=read(pre+'command.txt'),stdout=read(pre+'check.stdout'),
                                    stderr=read(pre+'check.stderr'),versions=versions,reason=v['reason'])
            archives.append(dict(name=a['name'],artifact_id=a['id'],sha256=a['digest'],zip_base64=base64.b64encode(raw).decode()))
    assert set(receipts)==set(targets)
    store('official-'+group+'-receipts.json',dict(upstream=base,formal_conjectures=formal,mathlib=mathlib,targets=receipts,archives=archives))

if __name__=='__main__':collect(sys.argv[1])
