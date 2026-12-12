"""Independent exact Python replay of ramified rectangle and divisor-window tests."""
from math import gcd, isqrt
from collections import Counter
import json
from functools import reduce

CASES = [(65,18,2),(377,36,3),(1313,108,4),(9265,125,3),
         (190385,160,4),(111605,256,3),(4390165,256,4),(1885,150,3),
         (1105,120,4),(1105,110,4)]
WINDOW = [(65,128,16),(1105,192,4),(377,192,8),
          (190385,160,4),(899405,128,4),(32045,256,3)]

def points(m,h,a,b,n=None):
    result = [(2*x+a,2*y+b) for y in range(h) for x in range(m)]
    return result if n is None else result[:n]

def evaluate(a,b,d):
    labels=set(); pins=[]
    for x,y in a:
        local={(x-u)**2+d*(y-v)**2 for u,v in b}
        labels.update(local); pins.append(len(local))
    assert 0 not in labels
    return dict(K=len(labels),gcd=reduce(gcd,labels),minPin=min(pins),
                maxPin=max(pins),edges=len(a)*len(b))

def mask(points,n,seed):
    p=points[:]
    for i in range(len(p)-1,0,-1):
        seed=(1664525*seed+1013904223)&0xffffffff
        j=seed%(i+1); p[i],p[j]=p[j],p[i]
    return p[:n]

def alphabet(m,h,d):
    # Independent direct integer metric count, no factor allocation enumeration.
    f=Counter(x*x+d*y*y for x in range(1,2*m,2) for y in range(1,2*h,2))
    return dict(K=len(f),maxFiber=max(f.values()),exactPairs=sum(c*(c-1)//2 for c in f.values()))

def run():
    rows=[]; stress=[]
    for d,m,h in CASES:
        n=m*h; a=points(m,h,0,0)
        s=isqrt(n); s+=s*s<n; t=(n+s-1)//s
        rows.append(dict(d=d,M=m,H=h,n=n,halfShift=evaluate(a,points(m,h,1,1),d),
                         axialControl=evaluate(a,points(m,h,1,0),d),
                         squareControl=evaluate(points(s,t,0,0,n),points(s,t,1,1,n),1),
                         alphabet=alphabet(m,h,d)))
    for d,m,h in WINDOW:
        n=m*h; a=points(m,h,0,0); b=points(m,h,1,1)
        w=sum(d%e==0 and e+d//e<=2*m-1 for e in range(1,d+1))
        stress.append(dict(d=d,M=m,H=h,n=n,W=w,full=evaluate(a,b,d),
                           sparse=evaluate(mask(a,n//3,12345+d),mask(b,n//3,54321+d),d),
                           alphabet=alphabet(m,h,d)))
    return dict(rows=rows,stress=stress,completeEdges=sum(sum(r[k]['edges'] for k in ('halfShift','axialControl','squareControl')) for r in rows)+sum(r['full']['edges']+r['sparse']['edges'] for r in stress))

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,separators=(',',':')))
