"""Read back global congruence as restrictions on the original integers and cancel only units."""
import json,itertools,math
from pathlib import Path
from fractions import Fraction
H=Path(__file__).resolve().parent;R=H.parents[1];D=H.parent/'root7-orientation';s=(D/'independent72.py').read_text();n={'__file__':str(D/'independent72.py')};exec(s[:s.index('d=json.loads')],n);arith=n['arithmetic'];d=json.loads((R/'general/ratio2/twist7-certificate/final.json').read_text())
v2=(2,0,1,6);V=list(map(tuple,json.loads((D/'prime829.json').read_text())['survivors']));z=json.loads((H/'ternlog.json').read_text());gr=z['generators'];w=(2,0,1,25);l3=tuple(sum(a*(b[j]//3)for a,b in zip(w,gr))%27 for j in [0,1]);sd3={tuple(i)for i,(a,b)in z['logs']if (a//3%27,b//3%27)==l3 and a%3==b%3==0}
F=Fraction;g=[[F(x),F(y)]for x,y in d['generator_logs']]
def norm(x,y):
 v=(y-123*x)/2
 return (int(x)%8,int(v)%8)if x.denominator==v.denominator==1 else None
q=norm(*(sum(k*b[j]for k,b in zip(v2,g))for j in [0,1]));des={(i,t,z)for i,t,z,m in d['dyadic_disks']if 13975888 in m};sd2={(t,z)for i,t,z,x,y in d['point_logs']if (i,t,z)in des and norm(2*F(x),F(y))==q}
def cells(m,ds):
 return {(x,t*x%m)for t,z in ds for x in range(m)if ((t**5-2)*x**4-5*(t**3-2)*x*x+4*(t-2))%m==0 and (2*(t**5-2)*x*x-5*(t**3-2)-z)%m==0}
def residue(X,m):return sorted({(x%m,y%m)for x,y in X})
dy=cells(256,sd2);tr=cells(729,sd3)
assert residue(dy,32)==[(7,8),(25,24)] and residue(tr,81)==[(7,8),(74,73)]
assert {t%32 for t,z in sd2}=={24} and {t%243 for t,z in sd3}=={140}
# From these rational-direction conditions the integer linear form has each divisor,
# even if a particular earlier center has further factors.
M=32*243;ps=[];detail={}
for pp,fn,e in [(D,'cert72.json',9),(H,'cert216.json',27)]:
 for r in json.loads((pp/fn).read_text())['tables']:
  p=r['prime'];W=[tuple(a%e for a in w)];A=arith(r['jacobian2'],16,V);B=arith(r['jacobian3'],e,W);pts={tuple(v)for v in r['joined']};keep={v for v in pts if any(A(x,v)for x in V)and B(W[0],v)}
  if p in detail:keep&={tuple(u)for u in detail[p]}
  detail[p]=sorted(keep)
for p,uv in detail.items():
 control=(8*pow(7,-1,p)%p,-822*pow(343,-1,p)%p);assert control in uv
 if {t for t,z in uv}=={control[0]}:ps.append(p);M*=p
assert 37 in ps
print(json.dumps(dict(mod32_centers=residue(dy,32),mod81_centers=residue(tr,81),slope_mod32=24,slope_mod243=140,ordinary_primes_forced_to_overlap_direction=sorted(ps),signed_post_sieve_counts={p:len(v)for p,v in detail.items()},divisor_of_7y_minus_8x=M,original_solved=False),indent=2))
