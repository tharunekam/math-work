from pathlib import Path
import hashlib,json,gzip,sys,subprocess
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve(); n=int(sys.argv[2]);limit=int(sys.argv[3]);start=int(sys.argv[4]) if len(sys.argv)>4 else 0
def git(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pins={'search.py':'89e6b92dcfc6019eaa6361d64d5cb82675323022','check.cjs':'6ec32bb581badc60b4a1dda38372facb1959c738','search.cpp':'631f183927ef4f8d4f6cfae97664c1a53d66870f'}
assert all(git(src/f)==h for f,h in pins.items())
root=next(p for p in here.parents if (p/'input/inputs/formula.cnf').exists());formula=root/'input/inputs/formula.cnf'
raw=gzip.decompress((here.parent/'secondary/source-guards.json.gz').read_bytes());assert hashlib.sha256(raw).hexdigest()=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612';roots=src/'roots.json';roots.write_bytes(raw)
gs=json.loads(raw);base=Path('/dev/shm/w117-region181-failed-literals/original')
if not base.exists():raise RuntimeError('run original-only --census on frozen exact181.goals first')
vals={l[0]:l[2:-1] for s in base.read_text().splitlines()if (l:=list(map(int,s.split())))[1]==0};goals=[int(x.split()[0])for x in(here/'exact181.goals').read_text().splitlines()];assert sorted(vals)==sorted(goals)and len(goals)==181
targets=src/'targets.json';targets.write_text(json.dumps([dict(id=k,guard=gs[k],original_unit_closure=vals[k])for k in goals]));exe=src/'native'
shared=Path('/home/agent/w117-chunk-runtime/shape-reductions-hit')
if shared.is_file() and hashlib.sha256(shared.read_bytes()).hexdigest()=='937565d0a58182c85136775265e7ba77fd8c62b87376abbe6b40c9533e5aef82':exe=shared
elif not exe.is_file():subprocess.run(['g++','-std=c++20','-O3','-march=native',str(src/'search.cpp'),'-o',str(exe)],check=True)
out=here/f'edge-lookahead-{n}s-part{start}';out.mkdir(exist_ok=True)
subprocess.run(['python3',str(src/'search.py'),str(formula),str(roots),str(targets),str(exe),str(src/'check.cjs'),str(out),'--start',str(start),'--limit',str(limit),'--seconds',str(n),'--policy','lookahead'],check=True)
