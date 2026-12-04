"""Necessary p-adic linear restrictions on squareclasses of all three positive linear factors."""
from pathlib import Path
from math import prod,isqrt
import json,sys
from sympy import factorint,isprime
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'last-five-curve'),str(here.parent/'elliptic-search')]
from local_descent import genlocal,local_class,ker,insert
from scan import known
from primality import certify

def prepare(row):
 t,s=row['t'],row['s'];b=12*t+7;c=12*t*t+19*t+8
 vals={'t1':t+1,'b':b,'t3':3*t+1,'t4':4*t+1,'L':b-1}
 return prepare_curve(b,c,known(t,s),vals,dict(t=t,s=s,index=row['index']))

def prepare_curve(b,c,seed_xs,vals,meta):
 assert b>1 and c>b
 assert all(isqrt((x+1)*(b*x+1)*(c*x+1))**2==(x+1)*(b*x+1)*(c*x+1) for x in seed_xs)
 fac={};bad=[]
 for key,n in vals.items():
    d={int(p):int(e) for p,e in factorint(n,limit=50000).items()};fac[key]=d
    assert prod(p**e for p,e in d.items())==n
    bad.extend(p for p in d if certify(p) is None)
 if bad:return dict(meta,status='factor-gap',unverified_cofactors=sorted(set(bad)))
 # For p in c, each proven small divisor may impose an additional local restriction.
 # Any unresolved cofactor of c can be omitted: this step needs only necessary conditions.
 cf={int(p):int(e) for p,e in factorint(c,limit=2000).items()};cfpr=[p for p in cf if certify(p) is not None]
 pr=sorted(set().union(*fac.values()))
 for difference in (b-1,c-1,c-b):
    for p in pr:
        while difference%p==0:difference//=p
    assert difference==1
 inc=[];prc=set()
 for p in pr:
    modes=[]
    if (b-1)%p==0:modes.append(2)
    if (c-1)%p==0:modes.append(1);prc.add(p)
    if (c-b)%p==0 and c%p:modes.append(3);prc.add(p)
    bas={}
    for a in modes:
        if insert(bas,a):inc.append((p,a))
 # Coordinate pair is (d_c,d_b); because (b,c) is the Kummer image of X=0,
 # multiplying by the global offset (b,c) does not change local image membership.
 eqs=[];places=[];es=[-b,-c,-b*c];Xs=[0]+[b*c*x for x in seed_xs]
 for p in sorted(set(pr+cfpr+[2])):
    bits,base,points=genlocal(p,es,Xs)
    cols=[]
    for u,a in inc:
        q=local_class(u,p);cols.append((q if a&1 else 0)|((q<<bits) if a&2 else 0))
    for orient in ker(base,2*bits):
        eqs.append(sum(1<<j for j,cv in enumerate(cols) if (cv&orient).bit_count()%2))
    places.append(dict(p=p,points=points))
 space=ker(eqs,len(inc));ksub={}
 for vec in space:
    v=0
    for j,(p,a) in enumerate(inc):
        if a&1 and vec>>j&1:v^=1<<pr.index(p)
    insert(ksub,v)
 ks=[0]
 for m in ksub.values():ks += [v^m for v in ks]
 classes=sorted(prod(p for j,p in enumerate(pr) if mask>>j&1) for mask in ks)
 return dict(meta,b=b,c=c,fully_factored=fac,large_prime_certificates={p:certify(p) for p in set(pr)|set(cfpr) if p>=2**64},c_factorization_attempt=cf,certified_c_divisors=cfpr,k_support=sorted(prc),raw_k_count=2**len(prc),original_incidence_basis=inc,local_certificates=places,homogeneous_equations=eqs,integral_pair_space_dim=len(space),projected_k_dim=len(ksub),squareclasses=classes,status='projected')
if __name__=='__main__':
 rows=json.loads((here/'preflight.json').read_text())
 for i in map(int,sys.argv[1:]):
    row=next(r for r in rows if r['index']==i);out=prepare(row)
    (here/f'projection-{out["t"]}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(i,out['t'],out['status'],out.get('raw_k_count'),len(out.get('squareclasses',[])),out.get('unverified_cofactors',[]),flush=True)
