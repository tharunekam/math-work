"""List or materialize reproducible Lean jobs for each retained source parent.

python plan_coverage_jobs.py list > parents.json
python plan_coverage_jobs.py build outdir --level 10 --parent 5521

Each job uses the common global catalogue and the exact compressed witness tree.
The file order ends with a theorem for all 4^(n-1) incident assignments. Files
between the data and the result can be compiled independently.
"""
import argparse
import json
import lzma
from pathlib import Path
import subprocess
import sys
from emit_level import load

base=Path(__file__).resolve().parent
models=load()
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('action', choices=['list','build'])
parser.add_argument('out', nargs='?', type=Path)
parser.add_argument('--level',type=int,choices=range(5,11))
parser.add_argument('--parent',type=int)
parser.add_argument('--chunk',type=int,default=8)
parser.add_argument('--depth',type=int,default=2)
a=parser.parse_args()
if a.action=='build' and a.out is None:parser.error('build requires an output directory')
if a.chunk<1:parser.error('chunk must be positive')
jobs=[]
for n in ([a.level] if a.level else range(5,11)):
    parents=[j for j,(m,kept,_) in enumerate(models) if m==n-1 and kept]
    with lzma.open(base / f'cubes-{n}.jsonl.xz','rt') as stream:
        for parent,line in zip(parents,stream,strict=True):
            if a.parent is not None and parent!=a.parent:continue
            root,words,nodes=json.loads(line)
            prefix=f'C{n}P{parent}'
            job={'level':n,'global_parent':parent,'decisions':len(nodes),'leaf_embeddings':len(words),'covered_assignments':4**(n-1),'module_prefix':prefix}
            if a.action=='build':
                out=(a.out / prefix).resolve();out.mkdir(parents=True,exist_ok=True)
                full=out/(prefix+'Full.lean')
                subprocess.run([sys.executable,base/'emit_cubes.py',str(n),str(parent),full,'--chunk',str(a.chunk)],check=True,stdout=sys.stderr)
                subprocess.run([sys.executable,base/'split_cube_module.py',full,out,prefix,'--depth',str(a.depth)],check=True,stdout=sys.stderr)
                job['order']=(out/'order.txt').read_text().splitlines()
            jobs.append(job)
if not jobs:parser.error('no retained parent matched the selection')
print(json.dumps(jobs,indent=2))
