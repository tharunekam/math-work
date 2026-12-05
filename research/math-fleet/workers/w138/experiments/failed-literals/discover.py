"""Find short single-sign consequences of the original CNF under bounded SAT probing."""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path
root=Path.cwd().resolve()
os.chdir(root/'w138-solver-local')
sys.path.insert(0,str(Path('verification/w138-e107-solver').resolve()))
import solve as s
runner='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
out=root/'w138-split/probe'
rows=[row for _,row in s.ROWS]
canon=''.join(' '.join(map(str,c))+' 0\n' for c in rows).encode()
def closure(extra):
    known=set(extra)
    while True:
        before=len(known)
        for c in rows:
            if any(l in known for l in c):continue
            free=[l for l in c if -l not in known]
            if not free:return known,True
            if len(free)==1:known.add(free[0])
        if len(known)==before:return known,False
def run(extra,limit):
    add=''.join(f'{x} 0\n' for x in extra).encode()
    hdr=f'p cnf {len(s.VARS)} {len(rows)+len(extra)}\n'.encode()
    r=subprocess.run([runner,'--plain','--stabilizeonly','--no-chrono','-c',str(limit),'-q','-n'],input=hdr+canon+add,stdout=subprocess.PIPE)
    return r.returncode
def getid(spec):
    t=tuple(int(x,16) for x in spec[:3])
    return (1 if spec[3]=='1' else -1)*(s.VARS.index(('color',*t))+1)
def fmt(l):
    return ''.join(format(x,'x') for x in s.VARS[abs(l)-1][1:])+str(int(l>0))
if __name__=='__main__':
    opts=sys.argv[1:]
    extra=list(map(getid,opts))
    fixed,contr=closure(extra)
    print('fixed by pure propagation',len(fixed),'contradiction',contr,flush=True)
    keys=[v+1 for v in range(560) if v+1 not in fixed and -(v+1) not in fixed]
    # Test triples nearest to the prescribed central block first.
    keys.sort(key=lambda n:(max(abs(k-8) for k in s.VARS[n-1][1:]),s.VARS[n-1][1:]))
    wins=[]
    dest=out/('discover-'+('_'.join(opts) if opts else 'base')+'.json')
    maxn=int(os.environ.get('PROBE_LIMIT','260'))
    for count,k in enumerate(keys[:maxn],1):
        for a in (k,-k):
            driven,conflict=closure(extra+[a])
            if conflict:
                signal='BCP'
            else:
                rc=run(extra+[a],45)
                if rc!=20:continue
                signal='UNSAT45'
            obj={'trial':fmt(a),'entailed':fmt(-a),'id':a,'method':signal,'driven':len(driven)}
            wins.append(obj)
            print(count,obj,flush=True)
            dest.write_text(json.dumps(wins,indent=2)+'\n')
    print('finished',len(wins),flush=True)
