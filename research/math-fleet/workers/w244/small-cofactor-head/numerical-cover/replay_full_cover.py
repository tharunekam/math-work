"""Replay the two-ended H4 computation from the sorted initial prefix exceptions."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import gzip,json,subprocess
from budgets import budgets

def write_budget(path,p,s,last):
    path.write_text(''.join(f'{c} {y} {b}\n' for c,y,b in budgets(p,s,last)))

def main():
    ap=ArgumentParser()
    ap.add_argument('prefixes',type=Path,help='all-prefixes.txt.gz from the independent leading-prefix sweep')
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    work=args.output.resolve();work.mkdir(parents=True,exist_ok=True)
    root=Path(__file__).resolve().parent
    raw=gzip.decompress(args.prefixes.read_bytes())
    if sha256(raw).hexdigest()!='296a3d526ce86e678ec9b5429243287dcb163813669ed56249974a9fc5067903':
        raise ValueError('Initial exceptions differ from the recorded nine-digit prefix computation')
    vals=list(map(int,raw.splitlines()))
    assert len(vals)==212669 and vals==sorted(set(vals))
    bins=defaultdict(list)
    for v in vals:bins[v//10**7].append(v)
    for name in ['sparse_suffix','refine']:
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',root/(name+'.cpp'),'-o',work/name],check=True)
    write_budget(work/'nine-two.budget',9,2,6)
    states=set()
    for y in range(10,100):
        if not bins[y]:continue
        dest=work/f'residues-{y}.txt'
        proc=subprocess.run([work/'sparse_suffix',str(y),work/'nine-two.budget',dest],
            input=''.join(f'{v}\n' for v in bins[y]),capture_output=True,text=True,check=True)
        band,count,covered,unresolved,distinct=map(int,proc.stdout.split())
        assert band==y and count==len(bins[y]) and covered+unresolved==100*count
        before=len(states)
        for row in dest.read_text().splitlines():
            z,a,b=row.split();mask=int(a,16)|(int(b,16)<<64)
            assert 0<mask<2**100
            states.update((int(z),r) for r in range(100) if mask>>r&1)
        assert len(states)-before==unresolved
    assert len(states)==539
    results=[{'p':9,'s':2,'examined':len(vals)*100,'unresolved':len(states)}]
    for p,expected in [(9,55),(10,20),(11,3),(12,1),(13,0)]:
        if p==9:new={(z,r+100*a) for z,r in states for a in range(10)}
        else:new={(10*z+a,r) for z,r in states for a in range(10)}
        inp=work/f'{p}-three.in';out=work/f'{p}-three.out'
        budget=work/f'{p}-three.budget';witness=work/f'{p}-three-passing.tsv'
        inp.write_text(''.join(f'{z} {r}\n' for z,r in sorted(new)))
        write_budget(budget,p,3,9)
        subprocess.run([work/'refine',str(p),'3',budget,inp,out,witness],check=True,capture_output=True)
        states={tuple(map(int,row.split())) for row in out.read_text().splitlines()}
        assert len(states)==expected and states.issubset(new)
        results.append({'p':p,'s':3,'examined':len(new),'unresolved':len(states),
            'residual_sha256':sha256(out.read_bytes()).hexdigest(),
            'passing_splits_sha256':sha256(witness.read_bytes()).hexdigest()})
    assert not states
    (work/'replay.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))

if __name__=='__main__':main()
