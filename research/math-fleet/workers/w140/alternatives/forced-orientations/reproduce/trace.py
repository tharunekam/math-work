"""Generate and independently verify a conditioned W140 LRAT with anonymous temporary files."""
from contextlib import ExitStack
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import random
import runpy
import subprocess
import sys
here=Path(__file__).resolve().parent
argv=argparse.ArgumentParser(description=__doc__)
argv.add_argument('literal',type=int)
argv.add_argument('seed',type=int)
argv.add_argument('--given',type=int,action='append',default=[],help='Preceding signed geometric conditions')
argv.add_argument('--core',type=Path,help='Use the original inputs of a verified trace of this same signed branch')
argv.add_argument('--plain',action='store_true',help='Disable early elimination during optional core refinement')
args=argv.parse_args()
sys.path.insert(0,os.environ['W140_CERT'])
import build_h1
from geometric_cnf import instance
vs,rows=instance()
for x in [*args.given,args.literal]:
    k=vs[abs(x)-1]
    if k[0]!='color' or any(elt[0]=='unit' and elt[1:4]==k[1:] for elt,_ in rows):
        raise ValueError('Invalid or repeated geometric cut')
    rows=rows+[(('unit',*k[1:],x>0),(x,))]
ids=list(range(1,len(rows)+1))
if args.core:
    selected=set()
    for ln in gzip.decompress(args.core.read_bytes()).splitlines():
        fields=list(map(int,ln.split()));z=fields.index(0,1)
        selected.update(i for i in fields[z+1:-1] if i<=len(rows))
    ids=sorted(selected)
    if len(rows) not in ids:raise ValueError('Condition is not used in input trace')
perm=list(range(1,len(vs)+1));random.Random(args.seed).shuffle(perm)
inv=[0]*len(vs)
for i,v in enumerate(perm,1):inv[v-1]=i
opts=['--plain','--stabilizeonly','--no-chrono']+([] if args.plain else ['--elim','--elimint=1','--subsume'])
here=Path(os.environ['W140_OUT']);here.mkdir(parents=True,exist_ok=True)
label=''.join(f'given{v}_' for v in args.given)
prefix=here/f'{label}{x}-s{args.seed}'
solver=Path(os.environ['W140_CADICAL'])
checker=Path(os.environ['W140_CHECKER'])
trimmer=runpy.run_path(str(Path(os.environ['W140_W93'])/'cert/replay.py'))['replay']
with ExitStack() as stack:
    def newfile(name):
        fd=os.memfd_create('w140-split-'+name)
        stack.callback(os.close,fd)
        return fd,Path('/proc/self/fd')/str(fd)
    _,original=newfile('original')
    fdc,cnf=newfile('renamed')
    fdr,raw=newfile('raw')
    _,logical=newfile('logical')
    fdt,trimmed=newfile('trimmed')
    build_h1.write_dimacs(original,vs,rows,list(range(1,len(vs)+1)))
    build_h1.write_dimacs(cnf,vs,[rows[i-1] for i in ids],perm)
    p=subprocess.run([str(solver),*opts,'--lrat','--no-binary',str(cnf),str(raw)],capture_output=True,pass_fds=(fdc,fdr),timeout=180)
    if p.returncode!=20:raise RuntimeError(p.stderr[:300])
    build_h1.restore_variable_ids(raw,logical,inv,ids,len(rows))
    trimmer(original,logical,trimmed)
    fdo=int(original.name)
    result=subprocess.run([str(checker),str(original),str(trimmed)],pass_fds=(fdo,fdt),capture_output=True,text=True)
    if result.returncode or 'c VERIFIED' not in result.stdout.splitlines():raise ValueError(result.stderr+result.stdout)
    total=0;originals=set();learned=0
    with trimmed.open() as trace:
        for ln in trace:
            fields=list(map(int,ln.split()));z=fields.index(0,1)
            parents=fields[z+1:-1];total+=len(parents);learned+=1
            originals.update(j for j in parents if j<=len(rows))
    trace=trimmed.read_bytes();gz=gzip.compress(trace,compresslevel=6,mtime=0)
    part=prefix.with_suffix('.gz.part')
    part.write_bytes(gz);part.replace(prefix.with_suffix('.lrat.gz'))
    info=dict(literal=x,given=args.given,seed=args.seed,atom=k,learned=learned,hints=total,originals=len(originals),
              cnf_sha256=hashlib.sha256(original.read_bytes()).hexdigest(),lrat_sha256=hashlib.sha256(trace).hexdigest(),
              checker_exit=result.returncode,checker_stdout=result.stdout,selection=len(ids),switches=opts)
    prefix.with_suffix('.json').write_text(json.dumps(info,indent=2)+'\n');print(json.dumps(info),flush=True)
