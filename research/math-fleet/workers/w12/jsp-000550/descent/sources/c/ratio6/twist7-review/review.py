"""Check the new ternary arithmetic in the class-seven matching reduction."""
import argparse, ast, json, shutil, subprocess, tempfile
from fractions import Fraction
from pathlib import Path
here=Path(__file__).resolve().parent
general=here.parents[2]/'general'/'ratio2'
ap=argparse.ArgumentParser();ap.add_argument('--gp',default='gp');args=ap.parse_args()
receipt=json.loads((general/'twist7-certificate'/'receipt.json').read_text())
f=lambda t:9*t**6+32*t**5-100*t**3+32*t+36
df=lambda t:54*t**5+160*t**4-300*t**2+32
roots=[a for a in range(243) if df(a)%243==0 and a%3]
assert roots==[80,136] and [f(r)%243 for r in roots]==[81,9]
N=3**7
squares={k*k%N for k in range(N)}
def disks(q):
 cells=set()
 for t in range(N):
  if t%3==0:continue
  a,b,c=(t**5-2)%N,(-5*(t**3-2))%N,4*(t-2)%N
  for v in squares:
   if ((a*v+b)*v+c)%N==0:
    cells.add((t%q,(2*a*v+b)%q))
 return sorted(cells)
small=disks(27)
assert len(small)==21 and small==[tuple(v)for v,_ in receipt['ternary_group'][0][-1]]
large=[list(row) for row in disks(243) if row[0]%3==2]
assert len(large)==76
with tempfile.TemporaryDirectory() as folder:
 root=Path(folder)
 shutil.copy(general/'twist4-certificate'/'even.gp',root/'even.gp')
 (root/'bad3log_cells.gp').write_text('disksJ='+str(large)+';\n')
 p=subprocess.run([args.gp,'-fq','-s','512M',str(here/'quadratic_log.gp')],cwd=root,text=True,capture_output=True,check=True)
 assert not p.stderr,p.stderr
 out=p.stdout.splitlines();g=ast.literal_eval(out[0].split(' ',1)[1])
 test=[ast.literal_eval(row.split(' ',1)[1]) for row in out[1:]]
 assert [g,test]==receipt['ternary_logs']
t=Fraction(8,7);z=2*(t**5-2)*49-5*(t**3-2)
assert z==Fraction(-822,343) and z*z==f(t)
print(json.dumps(dict(critical_roots_mod243=roots,critical_values_mod243=[81,9],loop_thicknesses=[4,2],
                      specialization_upper_bound=64,all_signed_disks_mod27=len(small),all_signed_log_disks_mod243=len(large),
                      generator_logs_mod81=g,independent_quadratic_jet_matches=len(test),overlap_signed_z=str(z)),indent=2))
