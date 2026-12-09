import json
from pathlib import Path
import sympy as sp
d,S=sp.symbols('d S')
base=[1+S,4+4*S,d*d,d*d+4*S,(d-2)**2,(d+2)**2,(d-1)**2+S,(d+1)**2+S]
def affine(q):return q[0]+q[1]*d+q[2]*d*d+q[3]*S
def factors(g):return [f for f,m in sp.factor_list(g)[1]]
items=[r for f in sorted(Path('.').glob('q8reflect[0-9]*.json')) for r in json.loads(f.read_text())]
components={};universal=[]
for row in items:
 w=list(map(int,row['w']));t=row['type'];P=affine(row['P']);Y=affine(row['Y'])
 if t=='graph':fs=factors(affine(row['constraint']))
 else:
  f=4*(base[w[4]]-base[w[1]]-d*d)+d*P
  n=S*(P**2-64*base[w[1]])+Y**2
  if t=='vertical':g=sum(int(v)*d**k for k,v in enumerate(row['constraint']))
  else:g=sp.gcd(f,n)
  if g==0:universal.append(row);continue
  fs=factors(g)
 for f in fs:
  if f not in components:
   gb=sp.groebner([f],d,S,order='lex',domain=sp.QQ)
   rem=lambda p,gb=gb: gb.reduce(sp.sympify(p))[1]
   old=set(map(rem,base));components[f]=(rem,[],bool(len(old)==8 and 0 not in old and rem(S)!=0))
  rem,sites,eligible=components[f]
  if not eligible:continue
  if t=='vertical' and (rem(4*(base[w[4]]-base[w[1]]-d*d)+d*P)!=0 or rem(S*(P**2-64*base[w[1]])+Y**2)!=0):continue
  if rem(Y-S*P)==0 or rem(Y+S*(P-8*d))==0:continue
  sites.append([str(rem(P)),str(rem(Y))])
out={str(f):sorted(set(map(tuple,v))) for f,(rem,v,ok) in components.items() if ok and v}
Path('q8-reflected-components.json').write_text(json.dumps({'universal':universal,'components':out},separators=(',',':')))
print(len(universal),len(out),max([0]+list(map(len,out.values()))),flush=True)
