"""Use global two-descent and choose a norm projection individually for each surviving squareclass."""
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json,sys
from local_rank import local,symbol,insert,vp
from integral_classes import solve
from later_fibers import factors
from fast_project import fast_records
from w10_follow import root_count
root=Path(__file__).resolve().parent

def sampled_local(roots,p):
    if p<=5000:return local(roots,p)
    image={0};count=0
    def add(vals):
        if vals[0]^vals[1]^vals[2]:return
        w=vals[0]+4*vals[1];image.update({z^w for z in image})
    for e in roots:add([symbol(e-r if e!=r else prod(r-s for s in roots if r!=s),p) for r in roots])
    for k in range(max(vp(abs(r-s),p)[0] for r,s in combinations(roots,2))+3):
        for j in range(1,66):
            for sign in (-1,1):
                for e in roots:
                    if len(image)==4:return 2,sorted(image),count
                    x=e+sign*j*p**k
                    if x in roots:continue
                    add([symbol(x-r,p) for r in roots]);count+=1
    return 2,list(range(16)),count  # ignore this local condition when the sample is inconclusive

def descent(t,s):
    b=12*t+7;c=12*t*t+19*t+8;roots=[-b,-c,-b*c]
    h,B,C1,C,B1=[set(factors(z)) for z in [c-b,b,c-1,c,b-1]]
    support=[h|B|C1,h|C|B1,B|C1|C|B1];pr=sorted(set.union(*support));S=[-1]+pr;n=len(S);piv={};places=[]
    for j,p in enumerate(pr,1):
        for i,w in enumerate([1<<j,1<<(n+j),(1<<j)|(1<<(n+j))]):
            if p not in support[i]:insert(piv,w)
    insert(piv,1|(1<<n))
    for p in sorted({2}|set(pr)):
        k,img,visits=sampled_local(roots,p);vals=[symbol(v,p) for v in S];cols=vals+[v<<k for v in vals]
        for w in range(1<<(2*k)):
            if all((w&x).bit_count()%2==0 for x in img):insert(piv,sum(((w&v).bit_count()%2)<<j for j,v in enumerate(cols)))
        places.append([p,img,visits])
    return dict(t=t,s=s,roots=roots,upper=2*n-len(piv)-2,primes=pr,places=places)

def project(abc,classes,exponent):
    bound=10**exponent;rows=[];points={};total=0;plan={}
    for cls in classes:
        ds=cls['squarefree'];choices=[]
        for i,j in combinations(range(3),2):
            l=3-i-j;a,b=abc[i],abc[j];fs=factors(b-a);d=ds[l];D=a*b*d
            streams=prod(1+sum(root_count(D,p,2*k) for k in range(1,e+1)) for p,e in fs.items())
            choices.append((streams,i,j,l,d))
        streams,i,j,l,d=min(choices);plan.setdefault((i,j,l,d),[]).append(ds)
    for (i,j,l,d),ds in plan.items():
        a,b=abc[i],abc[j];maxU=2*a*b*bound+a+b;count=0
        for u,v in fast_records(a*b*d,b-a,factors(b-a),maxU):
            count+=1;x,rem=divmod(u-a-b,2*a*b)
            if rem or not 1<=x<=bound:continue
            y2=prod(1+p*x for p in abc);y=isqrt(y2)
            if y*y==y2:points[x]=y
        rows.append(dict(pair=[i,j],omitted=d,classes=ds,candidates=count));total+=count
    return dict(abc=abc,exponent=exponent,plans=rows,candidates=total,marks=sorted(points.items()))

def main(seed,index,ex):
    t,s=seed,{4:27,47:274}[seed]
    for _ in range(index):t,s=1057*t+184*s+736,6072*t+1057*s+4232
    f=root/f'higher-descent-{seed}-{index}.json'
    if f.exists():r=json.loads(f.read_text())
    else:
        r=descent(t,s);r['integral']=solve(r);f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    print(t,'rank upper',r['upper'],'admissible',r['integral']['integral_candidates'],flush=True)
    if not ex:return
    result=project([1,12*t+7,12*t*t+19*t+8],r['integral']['classes'],ex)
    known={x for b in r['integral']['classes'] for x in b['known'] if 0<x<=10**ex};actual={x for x,y in result['marks']};assert known<=actual;result['extra']=sorted(actual-known)
    (root/f'higher-projection-{seed}-{index}-{ex}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(t,len(result['marks']),result['extra'],result['candidates'],flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
