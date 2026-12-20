"""Certify a range of original fifth-layer parent proofs against the checked model bank."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

p=argparse.ArgumentParser(description=__doc__)
for n in ['lean','rank','dependencies','out']:p.add_argument(n,type=Path)
p.add_argument('--first',type=int,default=0)
p.add_argument('--stop',type=int,default=223)
p.add_argument('--reverse',action='store_true')
p.add_argument('--stdlib',type=Path)
args=p.parse_args()
out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
kernel=args.lean.resolve()
dep=args.dependencies.resolve()
info=json.loads(args.rank.read_bytes())
assert len(info['parents'])==223 and len(info['models'])==1034
assert sum(len(es) for _,es in info['parents'])==2466
assert 0<=args.first<args.stop<=223
spec=importlib.util.spec_from_file_location('original',Path(__file__).with_name('make-census-edges.py'))
original=importlib.util.module_from_spec(spec);spec.loader.exec_module(original)
sources=dict(original.lean_modules(5,info))
model='E19CensusDepth5Models'
assert sources[model]==(dep/(model+'.lean')).read_text()
assert (dep/(model+'.exit')).read_text().strip()=='0'
assert (dep/(model+'.olean')).stat().st_size and not (dep/(model+'.stderr')).stat().st_size
version=subprocess.check_output([str(kernel),'--version'],text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
leanpath=os.pathsep.join(['.',str(dep)]+([str(args.stdlib.resolve())] if args.stdlib else []))
ids=range(args.first,args.stop)
if args.reverse:ids=reversed(ids)
for i in ids:
    name='E19CensusDepth5Parent'+str(i)
    src=sources[name]
    (out/(name+'.lean')).write_text(src)
    cmd=[str(kernel),'-j1','-DwarningAsError=true','-DElab.async=false',
         '--json','-o',name+'.olean',name+'.lean']
    (out/(name+'.command')).write_text('LEAN_PATH='+shlex.quote(leanpath)+' '+shlex.join(cmd)+'\n')
    run=subprocess.run(cmd,cwd=out,env={**os.environ,'LEAN_PATH':leanpath},capture_output=True)
    (out/(name+'.stdout')).write_bytes(run.stdout)
    (out/(name+'.stderr')).write_bytes(run.stderr)
    (out/(name+'.exit')).write_text(str(run.returncode)+'\n')
    assert run.returncode==0 and not run.stderr,(name,run.returncode,run.stdout[:500])
    m=[json.loads(l) for l in run.stdout.splitlines()]
    assert len(m)==1 and m[0]['severity']=='information'
    audit=m[0]['data'];theorem='E19CensusDepth5.parent'+str(i)
    ax=re.fullmatch("'"+re.escape(theorem)+r"' depends on axioms: \[([^\]]+)\]",audit)
    assert audit=="'"+theorem+"' does not depend on any axioms" or (
        ax and set(ax.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'})
    with (out/'records.ndjson').open('a') as log:
        log.write(json.dumps(dict(parent=i,edges=len(info['parents'][i][1]),
            source_sha256=sha256(src.encode()).hexdigest(),axioms=audit))+'\n')
    print(i,len(info['parents'][i][1]),flush=True)
