"""Permanently recover the original native witnesses from a fully authenticated 12-shard run."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import zipfile

REPO = 'tharunekam/math-work'
BRANCH = 'research/math-fleet/aux-w117-frontier6'
BASE = Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting')
SOURCE = BASE / 'direct-1200-1800/hosted-source'
TARGET = SOURCE / 'recovered-originals'
FORMULA = Path('research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf')
ROSTER = BASE / 'regional-first-four/canonical-roster.json'
REPLAYER = BASE / 'regional-first-four/check.cjs'

def digest(b):
    return hashlib.sha256(b).hexdigest()

def git_blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def read_api(endpoint):
    return json.loads(subprocess.check_output(['gh','api','repos/'+REPO+'/'+endpoint]))

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True)+'\n')

def authenticate(want, spec, artifact, zip_path, destination, roster, ids, direct):
    part = spec['part']
    assert artifact['id'] == spec['id'] and artifact['name'] == f'W117-181-exact-source-guards-part-{part}'
    assert artifact['digest'] == spec['digest'] and not artifact['expired']
    with zip_path.open('wb') as output:
        subprocess.run(['gh','api',f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"],stdout=output,check=True)
    assert zip_path.stat().st_size == spec['bytes'] == artifact['size_in_bytes']
    assert 'sha256:'+digest(zip_path.read_bytes()) == artifact['digest']
    results=[]
    with zipfile.ZipFile(zip_path) as bundle:
        scope=json.loads(bundle.read('scope.json'))
        assert scope['checkout']==want['head'] and scope['baseline_count']==1188
        assert scope['selected']==ids[part::12] and len(set(scope['positive']))==len(scope['positive'])
        positive=set(scope['positive']); assert positive<=set(scope['selected'])
        for i in scope['selected']:
            row=json.loads(bundle.read(f'{i}.json'))
            assert row['canonical_id']==i and row['guard']==roster[i]
            assert row['source_roster_git']==want['roster_source_blob'] and row['formula_sha256']==want['formula_sha256']
            assert (row['exit']==20)==row['source_checked']==(i in positive)
            if i not in positive:
                assert f'{i}.u16.gz' not in bundle.namelist()
                results.append({'id':i,'exit':row['exit'],'source_checked':False})
                continue
            packed=bundle.read(f'{i}.u16.gz'); raw=gzip.decompress(packed)
            assert digest(raw)==row['original_ordinal_sha256'] and digest(packed)==row['compressed_sha256']
            assert len(raw)==2*row['original_proof']['nodes']
            name=f'case{i}.u16.gz'; (destination/'cases'/name).write_bytes(packed)
            raw_file=zip_path.parent/f'case{i}.u16';raw_file.write_bytes(raw)
            replay=json.loads(subprocess.check_output(['node',str(REPLAYER),str(FORMULA),str(ROSTER),str(i),str(raw_file)],text=True));raw_file.unlink()
            for k,v in [('nodes','nodes'),('conflicts','true_conflicts'),('forced','single_red_inferences'),('branch','multiway_resolutions')]:
                assert replay[k]==row['original_proof'][v]
            record={'id':i,'file':f'case{i}.u16','gzip_parts':['cases/'+name],'packed_sha256':digest(packed),'sha256':digest(raw),'git':git_blob(raw),'bytes':len(raw),'nodes':replay['nodes'],'replay':replay}
            direct.append(record)
            results.append({'id':i,'guard':roster[i],'exit':20,'artifact':artifact['id'],'gzip_git':git_blob(packed),'source_checked':True,'raw_sha256':digest(raw),'replay':replay})
    print('Replayed original artifact',part,artifact['id'],'source guards',sorted(positive),flush=True)
    return {'part':part,'artifact':spec,'results':results}

def publish(destination):
    # Advance only the designated auxiliary ref. A competing research checkpoint is fetched and preserved.
    for attempt in range(6):
        subprocess.run(['git','fetch','--depth=1','origin','refs/heads/'+BRANCH],check=True)
        head=subprocess.check_output(['git','rev-parse','FETCH_HEAD'],text=True).strip()
        subprocess.run(['git','checkout','-B',BRANCH,head],check=True)
        TARGET.mkdir(parents=True,exist_ok=True)
        for f in destination.rglob('*'):
            if f.is_dir():
                continue
            out=TARGET/f.relative_to(destination);out.parent.mkdir(parents=True,exist_ok=True)
            if out.exists() and out.read_bytes()!=f.read_bytes():
                raise ValueError('Existing immutable source differs at '+str(out))
            if not out.exists():
                shutil.copyfile(f,out)
        subprocess.run(['git','add','--',str(TARGET)],check=True)
        if subprocess.run(['git','diff','--cached','--quiet']).returncode==0:
            return head
        subprocess.run(['git','-c','user.name=W117 source verification','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m','Green17 H4: preserve all recovered original historical ordinal tapes and independently verified receipts'],check=True)
        p=subprocess.run(['git','push','origin','HEAD:refs/heads/'+BRANCH],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode==0:
            result=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
            live=subprocess.check_output(['git','ls-remote','origin','refs/heads/'+BRANCH],text=True).split()[0]
            if live!=result:
                # A subsequent fast-forward also preserves the already pushed immutable commit.
                subprocess.run(['git','fetch','origin','refs/heads/'+BRANCH],check=True)
                subprocess.run(['git','merge-base','--is-ancestor',result,'FETCH_HEAD'],check=True)
            return result
        if not re.search(r'non-fast-forward|fetch first|stale info|cannot lock ref',p.stdout,re.I):
            raise RuntimeError(p.stdout[-1000:])
    raise RuntimeError('Six concurrent compare-and-swap retries; complete verified bundle preserved as artifact')

def main():
    want=json.loads((SOURCE/'full-12-request.json').read_bytes())
    assert want['run']==47543888412 and want['head']=='85d58120e1df02156dfe3bac0de5663dd53926d1'
    assert want['formula_sha256']==digest(FORMULA.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
    assert want['roster_sha256']==digest(ROSTER.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
    assert git_blob(REPLAYER.read_bytes())=='6ec32bb581badc60b4a1dda38372facb1959c738'
    run=read_api('actions/runs/'+str(want['run']));assert run['head_sha']==want['head'] and run['status']=='completed' and run['conclusion']=='success'
    assert run['head_branch']==BRANCH
    ars=read_api(f"actions/runs/{want['run']}/artifacts?per_page=100")['artifacts'];byid={a['id']:a for a in ars}
    jobs=read_api(f"actions/runs/{want['run']}/jobs?per_page=100")['jobs'];jobmap={x['id']:x for x in jobs}
    wanted=sorted(want['artifacts'],key=lambda x:x['part']);assert [s['part']for s in wanted]==list(range(12))
    roster=json.loads(ROSTER.read_bytes());assert len(roster)==2191
    floor=(BASE/'direct-1200-1800/fleet-floor-1188.json').read_bytes();assert git_blob(floor)=='1e8e672a1799fe7f737b0082ee5924161e287bf7'
    covered=set(json.loads(floor)['combined_ids']);ids=[i for i in range(1200,1801)if i not in covered];assert len(ids)==181
    output=Path(os.environ['RUNNER_TEMP'])/'w117-verified-ordinals';output.mkdir();(output/'cases').mkdir();parts=[];direct=[]
    with tempfile.TemporaryDirectory()as temp:
        for spec in wanted:
            part=spec['part'];job=jobmap[spec['job']];assert job['name']==f'solve ({part})' and job['conclusion']=='success'
            parts.append(authenticate(want,spec,byid[spec['id']],Path(temp)/f'{part}.zip',output,roster,ids,direct))
    direct.sort(key=lambda p:p['id']);assert len(set(x['id']for x in direct))==len(direct)
    assert sorted(y['id']for p in parts for y in p['results'])==sorted(ids)
    save(output/'direct.json',direct);save(output/'source-verification.json',{'input':want,'independent_replayer_blob':git_blob(REPLAYER.read_bytes()),'parts':parts,'source_positive_count':len(direct),'original_ordinal_words':sum(r['nodes']for r in direct),'whole_H4_proved':False})
    result=publish(output)
    print('Durable original source catalogue',result,'count',len(direct),'words',sum(r['nodes']for r in direct),flush=True)

if __name__=='__main__':
    main()
