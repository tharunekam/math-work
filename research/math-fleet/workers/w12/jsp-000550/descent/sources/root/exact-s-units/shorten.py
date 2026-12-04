"""Saturate the integral exponent lattice in 19 free coordinates, then reduce its norm."""
from pathlib import Path
from fractions import Fraction
import contextlib,io,json,math,subprocess,sys,ast
import runpy
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):s=runpy.run_path(str(here/'lift_units.py'))
piv,free,n=s['pivots'],s['free'],s['n']
sys.path.insert(0,str(here.parent))
from replay_ratio2 import GP,ENV,sha
r=len(free)
B=[[0]*r for j in range(n)]
for h,j in enumerate(free):B[j][h]=1
for j,a,row in reversed(piv):
 B[j]=[Fraction(-sum(v*B[k][i] for k,v in row.items()),a) for i in range(r)]
L=[[int(i==j) for j in range(r)] for i in range(r)]
def egcd(a,b):
 g0,g1=a,b;x0,x1=1,0;y0,y1=0,1
 while g1:q,m=divmod(g0,g1);g0,g1=g1,m;x0,x1=x1,x0-q*x1;y0,y1=y1,y0-q*y1
 return (g0,x0,y0) if g0>=0 else (-g0,-x0,-y0)
multipliers=[]
for row in B:
 dd=math.lcm(*(v.denominator for v in row))
 if dd==1:continue
 rr=[int(v*dd) for v in row];c=[sum(v*L[k][j] for k,v in enumerate(rr))%dd for j in range(r)]
 if not any(c):continue
 for j in range(1,r):
  if not c[j]:continue
  a,b=c[0],c[j];g,u,v=egcd(a,b)
  for k in range(r):
   h,t=L[k][0],L[k][j];L[k][0]=u*h+v*t;L[k][j]=-(b//g)*h+(a//g)*t
  c[0]=g;c[j]=0
 fac=dd//math.gcd(c[0],dd);assert fac%2
 for k in range(r):L[k][0]*=fac
 multipliers.append(fac);L=[list(map(int,row)) for row in hermite_normal_form(Matrix(L)).tolist()]
Z=[]
for row in B:
 vals=[sum(v*L[k][j] for k,v in enumerate(row)) for j in range(r)]
 assert all(v.denominator==1 for v in vals);Z.append(list(map(int,vals)))
gram=[[sum(v[i]*v[j] for v in Z) for j in range(r)] for i in range(r)]
pr='['+';'.join(','.join(map(str,row)) for row in gram)+']'
script='G='+pr+'; U=qflllgram(G,1); if(abs(matdet(U))!=1,error("non-unimodular"));print(vector(matsize(U)[2],j,vector(matsize(U)[1],i,U[i,j])));\n'
q=subprocess.run([str(GP),'-fq','-s','100M'],env=ENV,input=script.encode(),capture_output=True,timeout=180)
assert not q.stderr and q.returncode==0,(q.stderr[:460],q.stdout[:100])
cols=ast.literal_eval(q.stdout.decode());assert len(cols)==r and all(len(v)==r for v in cols)
out=[];rr=s['rr'];mw=s['witnesses'];pmap={}
for h,a,b in mw:
 x=int(h,16);v=a|(b<<36)
 while x and x.bit_length() in pmap:k,w=pmap[x.bit_length()];x^=k;v^=w
 assert x;pmap[x.bit_length()]=(x,v)
for col in cols:
 vv=[sum(a*b for a,b in zip(row,col)) for row in Z];assert all(sum(h*vv[i] for i,h in pairs)==0 for _,_,_,pairs in rr)
 mask=sum((v%2)<<i for i,v in enumerate(vv));w=mask;res=0
 while w:k,b=pmap[w.bit_length()];w^=k;res^=b
 out.append(dict(exponent_pairs=[[i,v] for i,v in enumerate(vv) if v],parity_mask=hex(mask),probe_characters=[res%2**36,res>>36]))
packet=dict(principals_sha256=s['pinned']['principals.jsonl'],divisor_rows_sha256=s['pinned']['divisor_rows.jsonl'],units=out)
(here/'short_units.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
print(json.dumps(dict(n=n,r=r,saturation_constraints=len(multipliers),free_lattice_index=math.prod(multipliers),maximum_exponent=max(abs(v) for w in out for _,v in w['exponent_pairs']),nonzero_exponents=[len(w['exponent_pairs']) for w in out],file_sha256=sha(here/'short_units.json')),indent=2))
