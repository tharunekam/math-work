from fractions import Fraction as Q
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import gzip,json,sys,subprocess
from collections import Counter
from sympy import factorint
root=Path.cwd()
sources=root/'verification/mo-511399'
from layout import here, sibling as p
sys.path.insert(0,str(p))
from replay_edges import edge
def key(roots):
    lo,mid,hi=sorted(map(Q,roots));x=(mid-lo)/(hi-lo);return min(x,1-x)
def previous():
    catalog=here/"reference-shapes.json"
    if catalog.is_file():return set(map(Q,json.loads(catalog.read_text())))
    geom=set()
    raw=list(sources.glob('two-ray-part-*.jsonl.gz'))+[sources/'two-orig-certificates.jsonl.gz']
    for f in raw:
        for line in gzip.open(f,'rt'):
            a,b,c=json.loads(line)['abc'];geom.add(key((-a*b,-a*c,-b*c)))
    for nm in ['rank12-global2.jsonl','rank7-global2.jsonl','icarm-4307-strong.jsonl']:
        for line in (sources/nm).read_text().splitlines():geom.add(key(json.loads(line)['roots']))
    for f in sources.glob('isogeny-*-models.jsonl.gz'):
        for line in gzip.open(f,'rt'):geom.add(key(json.loads(line)['roots']))
    for nm in ['isogeny-ray-input.txt','isogeny-later-input.txt']:
        f=sources/nm
        if f.is_file():
            for l in f.read_text().splitlines():geom.add(key(l.split()[:3]))
    for t in [4,47,9932,100831,20997716,213158159,44389163164,450616248767,-4,-689,-6988]:
        b=12*t+7;c=12*t*t+19*t+8;geom.add(key((-b,-c,-b*c)))
    return geom
def generate(H):
    old=previous();seen=set();rows=[];meta={}
    for d in range(1,H+1):
      for n in range(-H,H+1):
        if gcd(n,d)!=1:continue
        m=Q(n,d);t=(13-4*m-m*m)/(m*m-33);s=abs(2+m*(t+1))
        if t.denominator==1:continue
        assert s*s==33*t*t+46*t+17
        b=12*t+7;c=12*t*t+19*t+8;A=b*c
        roots=(-b,-c,-A)
        if not A or len(set(roots))<3:continue
        j=key(roots)
        if j in old or j in seen:continue
        seen.add(j)
        den=lcm(*(z.denominator for z in roots));K=prod(int(pr)**((int(e)+1)//2) for pr,e in factorint(den).items())
        E=[int(K*K*z) for z in roots];assert all(K*K*z==w for z,w in zip(roots,E))
        pts=[]
        for x in (0,4*t+1,(21*t+13+3*s)/2):
            ysq=(1+x)*(1+b*x)*(1+c*x)
            Y=Q(isqrt(ysq.numerator),isqrt(ysq.denominator));assert Y*Y==ysq
            u=K*K*A*x;v=K**3*A*Y
            assert v*v==prod(u-w for w in E)
            pts.append((u,v))
        row=[*map(str,E),str(len(pts)),'0','0','3',*(str(v) for point in pts for v in point),*(str(v) for e in E for v in (e,0,0))]
        rows.append(' '.join(row));meta[tuple(E)]=(str(m),str(t),str(s),K)
    return old,rows,meta

def make(H,R):
    old,rows,meta=generate(H)
    result=subprocess.run([str(p/'pair_edges'),str(R),'/dev/stdout','all'],input='\n'.join(rows)+'\n',text=True,stdout=subprocess.PIPE,check=True)
    total=Counter();hits={};special=[]
    for line in result.stdout.splitlines():
        rec=json.loads(line)
        if rec[0]=='edge':
            _,roots,sign,v,w=rec
            st=Counter()
            for abc,xs in edge(sorted(sign*r for r in roots),Q(v),Q(w),st):
                hits.setdefault((tuple(roots),abc),set()).update(xs)
            total.update(st)
        elif len(rec)==4:
            total['pool_abscissas']+=rec[1]
        else:
            rr=tuple(rec[0]);total['curves']+=1;total['pairs']+=rec[1];total['edges']+=rec[2];total['gcd_tests']+=rec[-1]
            if rec[2]:special.append([*meta[rr],rec[2]])
    assert total['curves']==len(rows)
    good=[dict(m=meta[rr][0],t=meta[rr][1],abc=abc,xs=sorted(xs)) for (rr,abc),xs in hits.items()]
    for z in good:
       for x in z['xs']:
          v=prod(1+a*x for a in z['abc']);assert isqrt(v)**2==v
    print(json.dumps(dict(height=H,radius=R,prior_crossratios=len(old),summary=total,hits=good,edge_fibers=special),separators=(',',':')),flush=True)
if __name__=='__main__':make(*map(int,sys.argv[1:]))

