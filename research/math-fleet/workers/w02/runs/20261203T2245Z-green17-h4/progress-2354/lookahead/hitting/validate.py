"""Compare signed-monotone hitting solver to brute force on deterministic small inputs."""
import itertools,json,os,random,subprocess,tempfile
from pathlib import Path
cwd=Path(__file__).resolve().parent
rng=random.Random(11224403)
tested=0
totals={}
for rep in range(220):
    n=rng.randrange(4,11)
    parts=[]
    for _ in range(rng.randrange(5,70)):
        positive=rng.randrange(3)==0
        k=rng.randrange(1,min(n,5 if positive else 7)+1)
        parts.append(tuple(i if positive else -i for i in rng.sample(range(1,n+1),k)))
    def solves(red):
        return all(any((abs(v) in red)==(v>0) for v in c) for c in parts)
    truth=any(solves({i+1 for i in range(n) if m & (1<<i)}) for m in range(1<<n))
    f=cwd/'random-check.cnf'
    f.write_text(f'p cnf {n} {len(parts)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in parts))
    r=subprocess.run([str(Path(os.environ.get('H4_SOLVER_BIN',cwd/'hitting')).resolve()),str(f),'2'],text=True,capture_output=True)
    assert r.returncode==(10 if truth else 20),(parts,r.stdout,truth)
    if truth:
        line=next(l for l in r.stdout.splitlines() if l.startswith('model red'))
        assert solves(set(map(int,line.split()[2:])))
    totals[str(truth)]=totals.get(str(truth),0)+1
    tested+=1
f.unlink()
print(json.dumps({'brute_force_agreement':tested,'by_satisfiability':totals}))
