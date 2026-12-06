"""Compile original-model geometry and its sharp source-counted marked-set upper bound."""
from pathlib import Path
import base64
import hashlib
import io
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import zipfile

root = Path(sys.argv[1]).resolve()
stage = sys.argv[2]
lane = int(sys.argv[3]) if len(sys.argv) > 3 else None
formal, out, inputs = (Path(d).resolve() for d in ('formal', 'receipts', 'inputs'))
out.mkdir(exist_ok=True)
inputs.mkdir(exist_ok=True)
source = Path(__file__).resolve().parent
evidence = Path('evidence').resolve()
plan = json.loads((source/'plan.json').read_bytes())
sha = lambda b: hashlib.sha256(b).hexdigest()
witnesses = {x['module']: x for x in plan['witnesses']}
version_string = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def replay(raw,original,n):
    words=[v[0] for v in struct.iter_unpack('<H',raw)];edges=[tuple(a+k*d for k in range(17)) for d in range(1,(n-1)//16+1) for a in range(n-16*d)];masks=[sum(1<<k for k in e) for e in edges];cursor=branches=forced=conflicts=deep=0
    def add(rs,blue,x):
        assert not (blue>>x)&1
        for y in rs:
            a,b=sorted((x,y));assert a<b;d=b-a
            if a>=d:blue|=1<<(a-d)
            if b+d<n:blue|=1<<(b+d)
            if d%2==0:blue|=1<<(a+d//2)
        return (x,)+rs,blue
    def walk(rs,rm,bs,depth):
        nonlocal cursor,branches,forced,conflicts,deep
        idx=words[cursor]-1;cursor+=1;assert 0<=idx<len(edges) and rm&masks[idx]==0;cnt=0
        for x in edges[idx]:
            if bs>>x&1:continue
            nxt,bb=add(rs,bs,x);walk(nxt,rm|(1<<x),bb,depth+1);bs|=1<<x;cnt+=1
        deep=max(deep,depth)
        if cnt==0:conflicts+=1
        elif cnt==1:forced+=1
        else:branches+=1
    rs=();bs=0
    for x in original:rs,bs=add(rs,bs,x)
    walk(rs,sum(1<<v for v in rs),bs,0);assert cursor==len(words)
    return dict(nodes=cursor,conflicts=conflicts,branch_nodes=branches,forced_nodes=forced,depth=deep)

version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}


def check(n):
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time')
    print('Checking',n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    found={}
    for line in log.splitlines():
        if " depends on axioms: [" in line:
            t,_,ax=line.partition(" depends on axioms: [");assert ax.endswith(']');ax=ax[:-1]
            assert set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'}
            found[t.strip().strip("'")]=ax
        elif line.endswith(' does not depend on any axioms'):found[line.removesuffix(' does not depend on any axioms').strip().strip("'")]=''
    return dict(module=n,command=cmd,exit=p.returncode,time=timer.read_text().strip(),stdout=log),found


def load_objects(key):
    name = 'W117-pure243-capacity-' + key
    dst = inputs/key
    subprocess.run(['gh','run','download',os.environ['GITHUB_RUN_ID'],'--repo',os.environ['GITHUB_REPOSITORY'],'--name',name,'--dir',str(dst)],check=True)
    report = json.loads((dst/'verified.json').read_bytes())
    assert report['head'] == os.environ['GITHUB_SHA'] and report['run'] == os.environ['GITHUB_RUN_ID']
    assert report['formal'] == fc and report['mathlib'] == ml and report['lean'] == version
    bundle = dst/'physical-sources-objects.tgz'
    assert sha(bundle.read_bytes()) == report['bundle_sha256']
    with tarfile.open(bundle,mode='r:gz') as t:
        for fname, expected in report['objects'].items():
            assert Path(fname).name == fname and fname.endswith(('.lean','.olean'))
            data = t.extractfile(fname).read()
            assert sha(data) == expected
            target = formal/fname
            if target.is_file(): assert target.read_bytes() == data
            else: target.write_bytes(data)
    return report


def stage_modules():
    if stage == 'base':
        base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip';assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
        with zipfile.ZipFile(base)as z:
         hs={n:h for h,n in (l.split()for l in z.read('sources.sha256').decode().splitlines())}
         with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
          for name in ['KernelBridge','ResidualCases']:
           f=name+'.lean';b=t.extractfile(f).read();assert sha(b)==hs[f];(formal/f).write_bytes(b)
        with zipfile.ZipFile(root/'full-kernel-partition/strongest/hitting/six-direct/case3/lean-sources.zip')as z:
         md=json.loads(z.read('verified-inputs.json'))
         for nm in ['PureCut','OriginalBridge']:
          b=z.read(nm+'.lean');assert sha(b)==md['source_sha256'][nm];(formal/(nm+'.lean')).write_bytes(b)
        return plan['base']
    assert load_objects('base')['modules'] == plan['base']
    if stage == 'cell': return plan['lanes'][lane]
    assert stage == 'join'
    covered = []
    for i, expected in enumerate(plan['lanes']):
        rows = load_objects('part-'+str(i))['modules']
        assert rows == expected
        covered.extend(rows)
    assert sorted(covered) == sorted(witnesses)
    return ['GeometryRoot']


mods = stage_modules()
aux_axioms = {}
numeric = []
for name in mods:
    local = source/(name+'.lean')
    if local.is_file():
        b = local.read_bytes()
        assert sha(b) == plan['source_sha256'][name]
        (formal/(name+'.lean')).write_bytes(b)
    if name in witnesses:
        w = witnesses[name]
        tape = base64.b64decode((evidence/w['ordinal_source']).read_bytes().strip(),validate=True)
        assert len(tape) == w['words']*2 and sha(tape) == w['sha256']
        stats = replay(tape,[x-1 for x in w['template_cells']],w['window'])
        assert (stats['nodes'],stats['conflicts'],stats['depth']) == (w['words'],w['conflicts'],w['depth'])
        numeric.append(dict(module=name,raw_sha256=w['sha256'],**stats))
    receipt, found = check(name)
    if name in witnesses:
        ns = 'Green17Patterns.'+witnesses[name]['stem']+'.'
        assert {ns+k for k in ('excluded','original_forward','original_backward')} <= set(found)
    if name == 'GeometryCapacity': assert 'Green17Marked243.capacity' in found
    if name == 'GeometryRoot': assert {'Green17Marked243.pure','Green17Marked243.original_forward','Green17Marked243.original_backward'} <= set(found)
    with (out/'steps.jsonl').open('a') as handle: handle.write(json.dumps(receipt)+'\n')
    aux_axioms.update(found)
    for ext in ('lean','olean'):
        p = formal/(name+'.'+ext)
        assert p.stat().st_size > 0
        objects[p.name] = sha(p.read_bytes())
target = out/'physical-sources-objects.tgz'
with tarfile.open(target,mode='w:gz',compresslevel=5) as t:
    for fname in sorted(objects): t.add(formal/fname,arcname=fname)
doc = dict(head=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],formal=fc,mathlib=ml,lean=version,stage=stage,lane=lane,modules=mods,native=numeric,objects=objects,axioms=aux_axioms,bundle_sha256=sha(target.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(doc,indent=2)+'\n')
print('Checked original 243 marked set capacity' if stage=='join' else 'Finished exact geometry '+stage,flush=True)
