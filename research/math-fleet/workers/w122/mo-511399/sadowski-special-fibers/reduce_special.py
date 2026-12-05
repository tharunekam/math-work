"""Saturate a verified full-rank sublattice and minimize heights before a signed-word scan."""
from pathlib import Path
from fractions import Fraction as F
import json,subprocess,sys
from special_fiber_rank import gp
p=Path(sys.argv[1]);r=json.loads(p.read_bytes())
t=r['t'];b=12*t+7;c=12*t*t+19*t+8;A=b*c;B=A+b+c;C=1+b+c
def gpvec(points):return '['+','.join('['+','.join(v)+']' for v in points)+']'
assert len(r['points'])==r['upper']==r['lower']
script='default(parisizemax,250000000);\n'
script+=f'E=ellinit([0,{B},0,{A*C},{A*A}]);V={gpvec(r["points"])};W=ellsaturation(E,V,1000);H=ellheightmatrix(E,W);T=qflllgram(H);rr=matsize(T)[1];\n'
script+='for(k=1,rr,Q=[0];for(i=1,rr,Q=elladd(E,Q,ellmul(E,W[i],T[i,k])));print(Q[1]," ",Q[2]));print("det ",matdet(T));\n'
res=subprocess.run([str(gp),'-fq','-s','64000000'],input=script,capture_output=True,text=True,timeout=160)
lines=res.stdout.splitlines();assert lines[-1] in ('det 1','det -1'),(res.stdout,res.stderr)
pts=[]
for ln in lines[:-1]:
 x,y=map(F,ln.split());assert y*y==x**3+B*x*x+A*C*x+A*A
 pts.append([str(x),str(y)])
assert len(pts)==r['upper']
out=dict(t=t,b=b,c=c,rank=r['upper'],saturation_prime_bound=1000,basis=pts,lll_unimodular_det=int(lines[-1].split()[1]))
base=p.parent; (base/f'fiber-{t}-reduced.json').write_text(json.dumps(out,indent=2)+'\n')
(base/f'fiber-{t}-words.txt').write_text(' '.join([str(i) for i in (1,b,c,len(pts))]+[v for row in pts for v in row])+'\n')
print(t,'reduced',len(pts))
