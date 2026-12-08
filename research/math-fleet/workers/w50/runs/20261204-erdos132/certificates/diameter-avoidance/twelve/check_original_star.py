"""Verify the 72 original orbit pages, their archive, and its physical no-star proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT=Path('research/math-fleet/workers/w50/runs/20261204-erdos132')
FIELDS='69ef22a0fd36494ad8d2926ff01fa0ad5aa8d86c'
FORMAL='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
PAGES=['CappedStarPageH%02d'%i for i in range(24)]+['CappedStarPageP%02d'%i for i in range(48)]
CORE=['FourCoefficient','SpectrumIrreducibility','SpectrumFields','FourCoefficientReal',
      'SpectrumFieldList','SmallFieldPullback','CappedStarElimination','CappedStarCharts','CappedStarBank']
GEOMETRY=['PlanarGram','CappedStarGeometry','CappedRealStar']
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):
    return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('stage',choices=['core','shard','archive'])
    ap.add_argument('--shard',type=int,default=0)
    args=ap.parse_args()
    workspace=Path.cwd()
    own=workspace/'own'
    formal=workspace/'formal'
    fields=workspace/'fields'
    prefix=own/ROOT/'certificates/diameter-avoidance/twelve'
    finite=fields/ROOT/'finite'
    kernel=workspace/'kernel'
    receipts=workspace/'receipts'
    receipts.mkdir(exist_ok=True)
    kernel.mkdir(exist_ok=True)
    assert git(own)==os.environ['GITHUB_SHA'] and git(fields)==FIELDS and git(formal)==FORMAL
    assert git(formal/'.lake/packages/mathlib')==MATHLIB
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
    search=[str((formal/p).resolve()) for p in paths.split(os.pathsep) if p]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(kernel),*search]))
    def source(name):
        for p in [prefix/(name+'.lean'),prefix/'pages'/(name+'.lean'),finite/(name+'.lean')]:
            if p.exists():return p
        raise FileNotFoundError(name)
    if args.stage!='core':
        manifests=[workspace/'inputs/star-core/manifest.json']
        if args.stage=='archive':
            manifests+=list(sorted((workspace/'inputs').glob('star-pages-*/manifest.json')))
            if len(manifests)!=13:raise ValueError('incomplete 12-shard download')
        seen=set()
        for f in manifests:
            manifest=json.loads(f.read_text())
            assert manifest['commit']==git(own) and manifest['lean']==version
            for row in manifest['reports']:
                name=row['name']
                if name in seen:raise ValueError('duplicate restored module '+name)
                seen.add(name)
                assert row['source_sha256']==sha(source(name)) and row['exit_status']==0
            for filename,expected in manifest['objects'].items():
                obj=f.parent/filename
                assert sha(obj)==expected
                shutil.copyfile(obj,kernel/filename)
        assert seen==set(CORE+(PAGES if args.stage=='archive' else []))
    targets=(CORE if args.stage=='core' else PAGES[args.shard::12] if args.stage=='shard' else
             ['CappedStarArchive',*GEOMETRY])
    reports=[]; objects={}
    for name in targets:
        src=source(name); data=src.read_text()
        assert not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|axiom)\b',data),name
        shutil.copyfile(src,kernel/(name+'.lean'))
        cmd=['lean','-j1','-s','65536','-o',name+'.olean',name+'.lean']
        print('+',' '.join(cmd),flush=True)
        log=receipts/(name+'.log')
        with log.open('w') as out:
            proc=subprocess.run(cmd,cwd=kernel,env=env,stdout=out,stderr=subprocess.STDOUT)
        contents=log.read_text()
        print(contents,end='',flush=True)
        proc.check_returncode()
        assert 'sorryAx' not in contents and 'warning:' not in contents,(name,contents)
        declared=re.findall(r'^#print axioms (\S+)',data,re.M)
        actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",contents,re.M)
        assert len(declared)==len(actual) and all(a==d or a.endswith('.'+d) for a,d in zip(actual,declared))
        for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',contents):
            assert not set(re.findall(r'[\w.]+',ax))-{'propext','Classical.choice','Quot.sound'}
        reports.append({'name':name,'source_sha256':sha(src),'command':cmd,'exit_status':0,'stdout_sha256':sha(log)})
        for obj in sorted(kernel.glob(name+'.*')):
            if obj.name.endswith('.lean'):continue
            dest=receipts/obj.name
            shutil.copyfile(obj,dest)
            objects[obj.name]=sha(dest)
    (receipts/'manifest.json').write_text(json.dumps({'commit':git(own),'lean':version,'fields':FIELDS,'formal':FORMAL,
        'mathlib':MATHLIB,'stage':args.stage,'reports':reports,'objects':objects},indent=2)+'\n')
if __name__=='__main__':main()
