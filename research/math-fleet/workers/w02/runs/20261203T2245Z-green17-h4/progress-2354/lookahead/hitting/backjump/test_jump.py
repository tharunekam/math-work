"""Verify standalone RUP traces, compare random small formulas against brute-force, and validate SAT models."""
from pathlib import Path
from itertools import product
import random,json,subprocess
p=Path(__file__).resolve().parent
def check(base,file):
    lookup=list(map(tuple,base))
    for raw in file.read_text().splitlines():
        row=list(map(int,raw.split()));rid=row.pop(0)
        assert rid==len(lookup)+1 and row[-1]==0
        k=row.index(0);c=row[:k];hints=row[k+1:-1]
        vals={-l for l in c}
        for j,h in enumerate(hints):
            assert h<rid
            q=lookup[h-1]; assert not(set(q)&vals),(rid,h)
            left=[v for v in q if -v not in vals]
            if j+1==len(hints):assert not left
            else:assert len(left)==1;vals.add(left[0])
        assert hints;lookup.append(tuple(c))
    assert lookup[-1]==()
    return len(lookup)-len(base)
def dimacs(formula): return [tuple(map(int,l.split()[:-1])) for l in formula.read_text().splitlines()[1:]]
def solve(c,rs):return all(any((abs(v) in rs)==(v>0) for v in q) for q in c)
rng=random.Random(74433);hist={True:0,False:0};filename=p/'small.cnf';cube=p/'empty.txt';cube.write_text('')
for _ in range(250):
    n=rng.randrange(3,10);c=[]
    for k in range(rng.randrange(4,65)):
        sgn=rng.choice((-1,-1,1));width=rng.randrange(1,min(n,3 if sgn<0 else 6)+1)
        c.append(tuple(sgn*x for x in rng.sample(range(1,n+1),width)))
    truth=any(solve(c,{j+1 for j in range(n) if mask&(1<<j)}) for mask in range(1<<n));hist[truth]+=1
    filename.write_text(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in c))
    proof=p/'small.lrat'
    proc=subprocess.run([str(p/'backjump'),str(filename),'3',str(cube),str(proof),'1048576'],capture_output=True,text=True)
    assert proc.returncode==(10 if truth else 20),(proc.returncode,proc.stdout,proc.stderr)
    if truth:
        red=next(l for l in proc.stdout.splitlines() if l.startswith('model red'))
        assert solve(c,set(map(int,red.split()[2:])))
    else:check(c,proof)
for f in (filename,proof,cube):f.unlink()
basefile=p.parent.parent.parent/'certificate/h4.cnf'
cube=p/'subtree-cube.txt'
vals=json.loads((p.parent.parent/'subtree/replay.json').read_text())['initial_split_cube']
cube.write_text(' '.join(map(str,vals))+'\n')
with (p/'subtree.log').open('w') as out:
    proc=subprocess.run([str(p/'backjump'),str(basefile),'5',str(cube),str(p/'subtree.lrat'),'1048576'],stdout=out)
assert proc.returncode==20
steps=check(dimacs(basefile)+[(v,) for v in vals],p/'subtree.lrat')
res={'small_formulas':250,'SAT_verified':hist[True],'UNSAT_original_RUP_verified':hist[False],
     'real_35_blue_CNF_plus_cube':{'RUP_steps':steps,'LRAT_bytes':(p/'subtree.lrat').stat().st_size}}
(p/'checks.json').write_text(json.dumps(res,indent=2)+'\n');print(res)
