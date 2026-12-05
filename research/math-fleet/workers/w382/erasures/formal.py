"""Compile original-affine proofs for every 21- and 22-site deletion of the two extremizers."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/p) for p in ('halves','extrema','affine')]
from assemble import render
from check import COMPILER,PIN,audit,kernel
from packed import ROOT,atoms,entries,family
from suffix_anchors import footprint,valid
from verify import EXTREMA,domain

LANES=32
GROUP=8

def ordered():
    @lru_cache(None)
    def drops(sites,k):
        if k==0:return [0]
        if len(sites)<k:return []
        first,*rest=sites
        rest=tuple(rest)
        return drops(rest,k)+[(1<<first)+r for r in drops(rest,k-1)]
    return [m-r for m in EXTREMA for k in (2,3)
            for r in drops(tuple(i for i in range(45) if m>>i&1),k)]

def load_cases():
    raw=(HERE/'compact-trees.jsonl.gz').read_bytes()
    receipt=json.loads((HERE/'compact-receipt.json').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==receipt['sha256'] and len(raw)==receipt['bytes']
    cases={}
    for line in gzip.decompress(raw).splitlines():
        m,t=json.loads(line)
        assert m not in cases and valid(m,footprint(t,40-m.bit_count()))
        cases[m]=t
    masks=ordered()
    assert len(masks)==len(cases)==4600 and set(masks)==set(cases)==set(domain(21)+domain(22))
    return cases,masks

def mappings(build):
    known={};module={}
    pattern=r'def (\w+A\d+) : Row 90 bounds :=\s*⟨⟨(\d+),(\d+),(\d+),(\d+),1⟩'
    for p in sorted(build.glob('*Atoms*.lean')):
        if not p.stem.startswith(('AdjacentPackedAtoms','ErasureAtoms')):continue
        for match in re.finditer(pattern,p.read_text()):
            row=tuple(map(int,match.groups()[1:]))
            assert row not in known
            known[row]=match[1];module[row]=p.stem
    return known,module

def prepare(build):
    original=json.loads((build/'plan.json').read_bytes())
    assert original['worker']=='fc105956bbf4a0a863ba88fad6ab32f2a39f6081'
    cases,masks=load_cases()
    used=set().union(*(entries(t) for t in cases.values()))
    known,_=mappings(build)
    expected=json.loads((HERE/'base-preflight.json').read_bytes())
    assert len(known)==expected['old_atoms']
    assert len(list(build.glob('AdjacentPackedAtoms*.lean')))==expected['old_atom_modules']
    assert (len(used),len(used & known.keys()),len(used-known.keys()),len(masks))==(
        expected['required'],expected['reused'],expected['new'],expected['source_profiles'])
    assert hashlib.sha256((build.parent/'adjacent-base.tar.gz').read_bytes()).hexdigest()==expected['inner_sha256']
    _,pages=atoms(used-known.keys(),build,'Erasure')
    with ThreadPoolExecutor(2) as pool:list(pool.map(lambda name:kernel(build,name),pages))
    shutil.copyfile(HERE/'ErasureDomain.lean',build/'ErasureDomain.lean')
    kernel(build,'ErasureDomain')
    plan=dict(worker=os.environ['GITHUB_SHA'],lanes=LANES,groups=(len(masks)+GROUP-1)//GROUP,
              required_windows=len(used),reused_windows=len(used&known.keys()),new_atoms=pages,
              original_base=original['worker'],compact_sha256=hashlib.sha256((HERE/'compact-trees.jsonl.gz').read_bytes()).hexdigest())
    (build/'erasure-plan.json').write_text(json.dumps(plan,indent=2)+'\n')

def lane(build,plan,index):
    assert 0<=index<LANES
    cases,masks=load_cases();known,module=mappings(build)
    groups=[]
    for i in range(plan['groups']*index//LANES,plan['groups']*(index+1)//LANES):
        name=f'ErasureGroup{i:03}'
        words=masks[i*GROUP:(i+1)*GROUP]
        needed=set().union(*(entries(cases[m]) for m in words))
        imports=sorted({module[k] for k in needed})
        family(words,cases,known,imports,build,name)
        kernel(build,name);groups.append(name)
    root=f'ErasureShard{index:02}'
    render(groups,build,root);kernel(build,root)
    verdict=audit(build,'Audit'+root,[(root,ROOT+'.'+root+'.family')])
    receipt=dict(lane=index,groups=groups,worker=plan['worker'],axioms=verdict)
    (build/f'erasure-lane{index:02}.json').write_text(json.dumps(receipt,indent=2)+'\n')
    with tarfile.open(f'erasure-lane-{index:02}.tar.gz','w:gz',compresslevel=2) as tar:
        for name in [*groups,root]:
            for ext in ('.lean','.olean','.command','.log'):
                path=build/(name+ext);tar.add(path,arcname=path.name)
        for p in (build/('Audit'+root+'.jsonl'),build/f'erasure-lane{index:02}.json'):
            tar.add(p,arcname=p.name)

def join(build,plan,version):
    masks=ordered()
    shards=[f'ErasureShard{i:02}' for i in range(LANES)]
    checked=[json.loads((build/f'erasure-lane{i:02}.json').read_bytes()) for i in range(LANES)]
    assert all(r['worker']==plan['worker'] and r['lane']==i for i,r in enumerate(checked))
    assert [g for r in checked for g in r['groups']]==[f'ErasureGroup{i:03}' for i in range(plan['groups'])]
    render(shards,build,'ErasureCatalogue');kernel(build,'ErasureCatalogue')
    source='''import ErasureCatalogue
import ErasureDomain
import AdjacentBank

namespace Erdos142Interval90.ErasureDomain
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.AdjacentHalves
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem aligned : ErasureCatalogue.words = allFaces := by decide +kernel

theorem upper {s : Nat → Bool} (free : Free s 90) {base k : Nat}
    (hb : base ∈ bases) (hk : k ∈ degrees) (erased : mask s 0 45 ∈ faces base k) :
    count s 0 90 ≤ 40 := by
  apply ErasureCatalogue.family bounds_sound free
  rw [aligned]
  exact listed hb hk erased

#print axioms upper
end Erdos142Interval90.ErasureDomain
'''
    (build/'ErasureUpper.lean').write_text(source)
    kernel(build,'ErasureUpper')
    verdict=audit(build,'AuditErasureUpper',[('ErasureUpper','Erdos142Interval90.ErasureDomain.'+q) for q in ('aligned','upper')])
    result=dict(worker=plan['worker'],compiler=version,exit_status=0,axioms=verdict,
                profiles=len(masks),within21=len(domain(21)),within22=len(domain(22)),plan=plan)
    (build/'erasure-receipt.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=('prepare','lane','join'));p.add_argument('build',type=Path)
    p.add_argument('--index',type=int)
    a=p.parse_args();build=a.build.resolve()
    version=subprocess.check_output(['lean','+'+PIN,'--version'],text=True).strip()
    assert COMPILER in version
    if a.mode=='prepare':prepare(build)
    else:
        plan=json.loads((build/'erasure-plan.json').read_bytes())
        assert plan['worker']==os.environ['GITHUB_SHA']
        if a.mode=='lane':lane(build,plan,a.index)
        else:join(build,plan,version)
