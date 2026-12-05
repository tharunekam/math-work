"""Use a second square approximation to cover every shift for the 21 certified small fibers."""
import json,hashlib
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt,lcm
from affine import times,square,value

def gap_bound(c,v):
    p=times(times([1,1],[1,8]),[1,c]);s=times(times([v+1,1],[8*v+1,8]),[c*v+1,c]);N=times(p,s)
    q=[Q(0)]*4;q[3]=Q(isqrt(N[6]))
    for k in [2,1,0]:q[k]=(N[3+k]-times(q,q)[3+k])/(2*q[3])
    d=lcm(*(z.denominator for z in q));g=[int(z*d) for z in q]
    R=[d*d*x-y for x,y in zip(N,times(g,g))]
    assert not any(R[3:])
    while R and not R[-1]:R.pop()
    assert R
    limit=max(1,1+2*sum(map(abs,g[:3]))//g[3],1+2*sum(map(abs,R))//g[3],1+max([abs(z)//abs(R[-1]) for z in R[:-1]]+[0]))
    return limit
def main():
    src=Path(__file__).resolve().parents[1]/'deep.json';J=json.loads(src.read_bytes());out=[]
    for row in J:
        t=row['t'];a,b,c=row['abc'];h=isqrt(2*t*t+7);z=(t*t-5)//4
        r,s=((h-t)//2)**2-1,((h+t)//2)**2-1
        assert h*h==2*t*t+7 and (a,b,c)==(1,8,2*t*t-1)
        marks=dict(row['marks'])
        assert row['status']=='completed' and all(Y*Y==value(c,X) for X,Y in marks.items())
        gap=3*(s-r);bound=gap_bound(c,gap)
        assert bound+gap<=int(row['bound'])
        pairs=[(x,x+gap) for x in marks if x+gap in marks];six=[xy for xy in pairs if len(set([1,r,z,s,*xy]))==6]
        out.append(dict(t=t,gap=gap,upperSmallerMark=str(bound),pairs=pairs,six=six))
    return dict(deepSha256=hashlib.sha256(src.read_bytes()).hexdigest(),M=3,rows=out)
if __name__=='__main__':print(json.dumps(main(),separators=(',',':')))
