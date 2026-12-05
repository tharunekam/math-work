"""Generate a witnessed subset of integral points on the published Herrmann–Pethő–Zimmer model."""
from math import isqrt,prod
import json
A=-9494304273243;B=11224300076670688758
roots=[-3556701,1696419,1860282]
def f(x):return (x*x+A)*x+B

def residue_points(low,high):
    mods=[64,9,5,7,11,13]
    q=1;good=[0]
    for m in mods:
        squares={i*i%m for i in range(m)}
        good=[r+q*j for r in good for j in range(m) if f(r+q*j)%m in squares];q*=m
    count=0;points=[]
    for r in good:
        for x in range(low+(r-low)%q, high+1,q):
            if roots[0]<=x<=roots[1] or x>=roots[2]:
                count+=1;v=f(x);s=isqrt(v)
                if s*s==v: points.append([x,s])
    return sorted(points),count

if __name__=='__main__':
    high=30_000_000
    points,count=residue_points(roots[0],high)
    print(json.dumps(dict(reference='E. Herrmann, A. Petho, H.G. Zimmer, On Fermat’s quadruple equations, Abh. Math. Sem. Univ. Hamburg 69 (1999) 283–291, via A. Dujella, Connections with elliptic curves §6.2',coeff=[0,A,B],roots=roots,closed=[roots[0],high],candidates=count,rankReported=4,points=points),separators=(',',':')))
