"""Reconstruct each proposed transverse point and test every remaining cube."""
from functools import lru_cache
from pathlib import Path
from fractions import Fraction as F
import json,sys
from fermat_basis import add,mul,rc
from weighted_completion_verify import verify
here=Path(__file__).resolve().parent
def run(ptsfile,hits):
    rr=[]
    for l in Path(ptsfile).read_text().splitlines()[1:]:
        a,b,c,d,*v=map(int,l.split());rr.append((F(a,b),F(c,d)))
    @lru_cache(None)
    def cross(i,j,m,n):
        a,b=rr[i],rr[j];g=b[0]**3-a[0]**3
        def p(x,y):s=x*x+x*y+y*y;return 12*s,36*(x+y)*s
        A,B=p(b[0],a[0]),p(b[1],a[1]);W=add(mul(A,m),mul(B,n))
        if W is None:return None
        X,Y=W;assert Y*Y==X**3-432*g*g
        u=(Y-36*g)/(6*X);v=(Y+36*g)/(6*X)
        assert v**3-u**3==g
        return u,v,u**3-a[0]**3
    count=[0]*5
    for l in (here/hits).read_text().splitlines():
        key,*ns=l.split();i,j,a,b,*rs=map(int,ns);out=cross(i,j,a,b)
        if out is None or out[2] in (0,rr[i][1]**3-rr[i][0]**3):count[0]+=1;continue
        if key=='unresolved':
            print('exact nonoriginal unresolved',i,j,a,b,flush=True);rs=range(len(rr))
        u,v,t=out
        if min(u,v)<=0:count[1]+=1;continue
        for r in rs:
            if r in (i,j):continue
            count[2]+=1;w=rc(rr[r][0]**3+t)
            if w is None:continue
            count[3]+=1;rows=[[*rr[i],u],[*rr[j],v],[*rr[r],w]]
            if min(sum(rows,[]))<=0 or len(set(sum(rows,[])))!=9:continue
            raw={'kind':'additive_roots','roots':[[str(z) for z in row] for row in rows]}
            print('FULL VERIFIED WITNESS',verify(raw),flush=True);(here/'verified_witness.json').write_text(json.dumps(raw)+'\n');count[4]+=1
    print('old-or-infinite, nonpositive transverse point, rational corners tested, exact corner cubes, full grids',count)
if __name__=='__main__':run(*sys.argv[1:])
