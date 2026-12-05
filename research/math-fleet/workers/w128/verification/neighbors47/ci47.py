"""Stage verified 48 artifacts, check disjoint 47 shards, and join their kernels."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.request

here=Path(__file__).resolve().parent
axioms={'propext','Classical.choice','Quot.sound'}
BRANCH='research/math-fleet/w128'
ARCHIVE='90b25dd752ffa1506d10caf926a362aeaed8b9b66cf17b6fd4a39a8b4817f488'
def digest(path):return sha256(path.read_bytes()).hexdigest()
def data(path):return json.loads(path.read_text())
def write(path,value):path.write_text(json.dumps(value,indent=2)+'\n')
def imported_sources(dest):
    return {p.stem:digest(p) for p in sorted(dest.glob('*.lean'))}
def lean_version(lean):
    v=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.33.1,' in v and '819816b2' in v,v
    return v
def compile_one(lean,paths,folder,source,memory=2600):
    folder.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    name=source.stem
    with (folder/(name+'.log')).open('w') as out:
        p=subprocess.run([str(lean),'-j1','-M',str(memory),'-o',str(folder/(name+'.olean')),source.name],cwd=source.parent,env=env,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode or not (folder/(name+'.olean')).is_file() or (folder/(name+'.olean')).stat().st_size<256:
        raise RuntimeError((name,p.returncode,(folder/(name+'.log')).read_text()[-2000:]))
def check_source_run(run,attempt):
    repo=os.environ['GITHUB_REPOSITORY']
    assert repo=='tharunekam/math-work'
    request=urllib.request.Request(f'https://api.github.com/repos/{repo}/actions/runs/{int(run)}/attempts/{int(attempt)}',
        headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','User-Agent':'w128-proof-replay'})
    with urllib.request.urlopen(request,timeout=30) as response:r=json.load(response)
    assert r['id']==int(run) and r['run_attempt']==int(attempt)
    assert r['head_repository']['full_name']==repo and r['head_branch']==BRANCH
    assert r['path']=='.github/workflows/w128-extrema.yml',r['path']
    jobs=urllib.request.Request(f'https://api.github.com/repos/{repo}/actions/runs/{int(run)}/attempts/{int(attempt)}/jobs?per_page=100',headers=dict(request.header_items()))
    with urllib.request.urlopen(jobs,timeout=30) as response:attempt_jobs=json.load(response)['jobs']
    assert any(j['name']=='verify' and j['conclusion']=='success' for j in attempt_jobs), 'The source verification job has not succeeded'
    return {'run_id':r['id'],'attempt':r['run_attempt'],'commit':r['head_sha']}
def prepare(out,download,lean,run,attempt,lanes):
    marker=check_source_run(run,attempt)
    recs=list(download.rglob('neighbor-verified.json'));assert len(recs)==1
    rec=data(recs[0]);assert rec['source_archive_sha256']==ARCHIVE
    assert rec['verified_neighbor_masks']==201 and rec['orientations']==2
    assert set(rec['theorems']['FourTermInterval.NeighborPacking.upper90_le48'])<=axioms
    for w,expected in rec['classification_receipt_sha256'].items():
        hits=[p for p in download.rglob('receipt.json') if p.parent.name=='check'+w]
        assert len(hits)==1 and digest(hits[0])==expected
    base=out/'base';gen=out/'sources';base.mkdir(parents=True,exist_ok=True);gen.mkdir(parents=True,exist_ok=True)
    for src in download.rglob('*.olean'):
        dst=base/src.name
        if dst.exists():assert digest(dst)==digest(src),src.name
        else:shutil.copyfile(src,dst)
    assert all((base/(m+'.olean')).stat().st_size>255 for m in ['Classify26','Classify32','NeighborVerified48','Neighbor48AfterClassification','NeighborPacking','ExtremaData','WindowBound90'])
    ver=lean_version(lean)
    for name in ['NearPrefix','PrefixConditions','DenseBranches','Neighbor47Reduction']:
        compile_one(lean,[base],base,here/(name+'.lean'))
    for file in ['near47.py','partition47.py']:
        subprocess.run([sys.executable,str(here/file)],check=True)
    values=json.loads(gzip.decompress((here/'near47-cases.json.gz').read_bytes()))
    expected=data(here/'NUMERICAL47.json')
    assert sha256(gzip.decompress((here/'near47-cases.json.gz').read_bytes())).hexdigest()==expected['uncompressed_certificate_sha256']
    assert [len(values[k]) for k in ['width32_at_least17','width32_exact18_at_right']]==[8081,121]
    for renderer in ['render47.py','render_right47.py']:
        subprocess.run([sys.executable,str(here/renderer),str(gen)],check=True)
    files=imported_sources(gen)
    independent=sorted(m for m in files if re.fullmatch(r'DenseBucket\d+|DenseRight\d+',m))
    assert len(independent)==410 and len(files)==560
    write(out/'plan.json',{'seed':marker,'seed_receipt':digest(recs[0]),'version':ver,'lanes':lanes,
        'source_sha256':files,'independent':independent,'base_sha256':{p.name:digest(p) for p in sorted(base.glob('*.olean'))}})
def shard(out,seed,lean,ix):
    plan=data(seed/'plan.json');assert 0<=ix<plan['lanes']
    assert lean_version(lean)==plan['version']
    names=plan['independent'][ix::plan['lanes']];src=seed/'sources';base=seed/'base';out.mkdir(parents=True,exist_ok=True)
    for name,h in plan['base_sha256'].items():assert digest(base/name)==h
    def run(name):
        path=src/(name+'.lean');assert digest(path)==plan['source_sha256'][name]
        compile_one(lean,[base,out],out,path)
    with ThreadPoolExecutor(2) as pool:list(pool.map(run,names))
    write(out/'shard.json',{'index':ix,'plan_sha256':digest(seed/'plan.json'),'modules':{name:digest(out/(name+'.olean')) for name in names}})
def join(out,seed,artifacts,lean):
    plan=data(seed/'plan.json');assert lean_version(lean)==plan['version']
    bundles=sorted(artifacts.rglob('shard.json'));assert len(bundles)==plan['lanes']
    src=seed/'sources';base=seed/'base';parts=out/'parts';finished=out/'joined'
    for folder in (parts,finished):folder.mkdir(parents=True,exist_ok=True)
    seen=set();indices=set()
    for entry in bundles:
        r=data(entry);ix=r['index'];assert ix not in indices and 0<=ix<plan['lanes'];indices.add(ix)
        assert r['plan_sha256']==digest(seed/'plan.json') and list(r['modules'])==plan['independent'][ix::plan['lanes']]
        for name,expected in r['modules'].items():
            source=entry.parent/(name+'.olean')
            assert digest(source)==expected and name not in seen
            seen.add(name);shutil.copyfile(source,parts/source.name)
    assert seen==set(plan['independent'])
    for name,h in plan['base_sha256'].items():assert digest(base/name)==h
    def run(name):
        source=src/(name+'.lean');assert digest(source)==plan['source_sha256'][name]
        compile_one(lean,[base,parts,finished],finished,source,8000 if name in {'DenseAll','NeighborVerified47'} else 2600)
    group=sorted(m for m in plan['source_sha256'] if re.fullmatch(r'DenseGroup\d+',m))
    assert len(group)==147
    with ThreadPoolExecutor(2) as pool:list(pool.map(run,group))
    for m in ['DenseAll','NeighborRight29','NeighborVerified47']:run(m)
    name='FourTermInterval.NeighborPacking.upper90_le47'
    log=(finished/'NeighborVerified47.log').read_text()
    match=re.fullmatch(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^]]*)\]\s*",log)
    assert match and set(match[1].split(', '))<=axioms
    write(finished/'verified47.json',{'scope':'Unconditional 90-position 4-AP-free Boolean selector cardinality cap. The registered target is 40.','bound':47,'theorem':name,'axioms':match[1].split(', '),'version':plan['version'],'source_48':plan['seed'],'verified48_receipt_sha256':plan['seed_receipt'],'generated_source_count':len(plan['source_sha256']),'independent_modules':len(seen),'join_groups':len(group),'plan_sha256':digest(seed/'plan.json')})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('stage',choices=['prepare','shard','join']);p.add_argument('--output',type=Path,required=True);p.add_argument('--input',type=Path,required=True);p.add_argument('--seed',type=Path);p.add_argument('--lean',type=Path,required=True);p.add_argument('--run');p.add_argument('--attempt');p.add_argument('--lanes',type=int,default=20);p.add_argument('--index',type=int)
    a=p.parse_args();out=a.output.resolve();inp=a.input.resolve();lean=a.lean.resolve()
    if a.stage=='prepare':prepare(out,inp,lean,a.run,a.attempt,a.lanes)
    elif a.stage=='shard':shard(out,inp,lean,a.index)
    else:join(out,a.seed.resolve(),inp,lean)
