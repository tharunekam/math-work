"""Shrink a fixed canonical signotope proof by resolving successive UNSAT cores."""
import argparse
import gzip
import hashlib
import json
import random
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'cert'))
from replay import replay


def dimacs(path):
    return [list(map(int,t.split()))[:-1] for t in path.read_text().splitlines() if t and t[0] not in 'pc']


def run(args):
    base=dimacs(args.base)
    rows=dimacs(args.augmented)
    assert rows[:len(base)]==base
    n=max(abs(x) for c in rows for x in c)
    if args.previous:
        raw=gzip.decompress(args.previous.read_bytes())
        # Restrict the base to the previous certificate's used original clauses.
        used={x for line in raw.splitlines() for x in list(map(int,line.split()))[list(map(int,line.split())).index(0)+1:-1] if x<=len(base)}
        active=sorted(used) + list(range(len(base)+1,len(rows)+1))
    else:
        active=list(range(1,len(rows)+1))
    if args.resume:
        active = json.loads(args.resume.read_text())['next_active']
    best=None
    args.out.mkdir(exist_ok=True)
    for k in range(args.rounds):
        seed=args.seed+k
        perm=list(range(1,n+1));random.Random(seed).shuffle(perm)
        inv=[0]*n
        for old,new in enumerate(perm,1): inv[new-1]=old
        def cv(x,mp):return (1 if x>0 else -1)*mp[abs(x)-1]
        with TemporaryDirectory(dir=args.out) as temp:
            d=Path(temp)
            cnf=d/'instance.cnf'
            with cnf.open('w') as f:
                print('p cnf',n,len(active),file=f)
                for i in active: print(*(cv(x,perm) for x in rows[i-1]),0,file=f)
            raw=d/'raw.lrat'
            with (d/'log').open('w') as f:
                result=subprocess.run([str(args.solver),'--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary',str(cnf),str(raw)],stdout=f,timeout=150)
            assert result.returncode==20
            path=d/'canonical.lrat'
            def rid(x):
                return active[x-1] if x<=len(active) else len(rows)+(x-len(active))
            with path.open('w') as out:
                if args.implications:out.write(args.implications.read_text())
                for line in raw.open():
                    fields=line.split()
                    if fields[1]=='d':continue
                    a=list(map(int,fields));sep=a.index(0)
                    assert min(a[sep+1:-1])>0
                    print(rid(a[0]),*(cv(x,inv) for x in a[1:sep]),0,*(rid(x) for x in a[sep+1:-1]),0,file=out)
            raw.unlink()
            trimmed=d/'trimmed.lrat'
            replay(args.base,path,trimmed)
            trace=trimmed.read_bytes(); used=set();count=0;learned=0
            for line in trace.splitlines():
                a=list(map(int,line.split()));j=a.index(0)
                if a[0]<=len(rows): used.add(a[0])
                for x in a[j+1:-1]:
                    if x<=len(rows):used.add(x)
                count+=len(a[j+1:-1]);learned+=1
            # Include the originals proving our shortcuts; retaining them only strengthens the next search.
            print('seed',seed,'instance',len(active),'next',len(used),'learned',learned,'hints',count,flush=True)
            if best is None or count<best:
                best=count
                output=args.out/f'best-{seed}-{count}.lrat.gz'
                pending=output.with_suffix('.pending')
                pending.write_bytes(gzip.compress(trace,mtime=0))
                pending.replace(output)
                proc=subprocess.run([str(args.checker),str(args.base),str(trimmed)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                assert proc.returncode==0 and 'VERIFIED' in proc.stdout
                (args.out/f'verified-{seed}.txt').write_text(proc.stdout+'\nSHA256 '+hashlib.sha256(trace).hexdigest()+'\n')
            active=sorted(used)
            (args.out/f'core-{seed}.json').write_text(json.dumps({'seed':seed,'next_active':active}))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('base','augmented','out','solver','checker'):p.add_argument(arg,type=Path)
    p.add_argument('--resume',type=Path);p.add_argument('--implications',type=Path);p.add_argument('--previous',type=Path)
    p.add_argument('--rounds',type=int,default=7);p.add_argument('--seed',type=int,default=37)
    run(p.parse_args())
