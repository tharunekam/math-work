"""Check every occurring single leaf cube with CaDiCaL."""
from pathlib import Path
import subprocess, tempfile, concurrent.futures,json,collections,itertools,sys
d=Path(sys.argv[1]).resolve();bb=(d/'rows.cnf').read_text().split('\n',1)[1].encode()
cubes={x[0]:tuple(map(int,x[1:])) for s in (d/'cubes.txt').read_text().splitlines() if (x:=s.split())}
pairs=[s.split()[:2] for s in (d/'roots.txt').read_text().splitlines()]
names=sorted({t for a,b in pairs for t in ['L'+a,'R'+b]})
tool=sys.argv[2] if len(sys.argv)>2 else 'cadical'
def run(n):
 ls=cubes[n];inp=f'p cnf 1040 {8779+len(ls)}\n'.encode()+bb+''.join(f'{x} 0\n'for x in ls).encode()
 p=subprocess.run([tool,'-q','-n','-t','10'],input=inp,capture_output=True)
 if p.returncode not in (10,20):raise RuntimeError((n,p.returncode,p.stderr))
 return n,p.returncode
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as e:answer=dict(e.map(run,names))
unsat={n for n,q in answer.items()if q==20};n=sum(1 for a,b in pairs if 'L'+a in unsat or 'R'+b in unsat)
print(len(unsat),n,sorted(unsat));(d/'single-root.json').write_text(json.dumps({'left_or_right_unsat':sorted(unsat),'covered':n,'statuses':answer},indent=2)+'\n')
