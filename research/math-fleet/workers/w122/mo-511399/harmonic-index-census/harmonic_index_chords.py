"""Search all short signed secants and torsion translates of the index-enumerated primitive curves."""
from itertools import combinations
from math import isqrt,gcd
from fractions import Fraction as Q
from collections import Counter
import gzip,json,sys
sys.set_int_max_str_digits(0)

def run(a,b,c,marks):
    D=a*b*c;B=a*b+a*c+b*c;E=a+b+c
    def f(x):return (1+a*x)*(1+b*x)*(1+c*x)
    points={v:isqrt(f(v))for v in {0,*marks}}
    assert all(y*y==f(x)for x,y in points.items())
    roots=[Q(-1,v)for v in [a,b,c]]
    delta=[(r-roots[(i+1)%3])*(r-roots[(i+2)%3])for i,r in enumerate(roots)]
    hits=set(marks);candidates=set()
    for x,y in points.items():
        candidates.add(Q(x))
        slope=Q(3*D*x*x+2*B*x+E,2*y)
        candidates.add((slope*slope-B)/D-2*x)
    for (x,y),(v,w) in combinations(points.items(),2):
        for sign in [-1,1]:
            slope=Q(y+sign*w,x-v)
            candidates.add((slope*slope-B)/D-x-v)
    for x in candidates:
        values=[x]+[r+e/(x-r)for r,e in zip(roots,delta)if x!=r]
        for v in values:
            if v.denominator==1 and v>0 and v.numerator not in hits:
                n=v.numerator;z=f(n);assert isqrt(z)**2==z;hits.add(n)
    return len(candidates),sorted(hits-set(marks))

if __name__=='__main__':
    seen=set();ts=Counter();hits=[];ns=set();largest=0
    for line in gzip.open(sys.argv[1],'rt'):
        row=json.loads(line)
        for n,a,b,c,xs in row['models']:
            b,c=int(b),int(c);d=gcd(gcd(a,b),c);a//=d;b//=d;c//=d
            if (a,b,c) in seen:continue
            seen.add((a,b,c));xs=list(map(lambda v:int(v)*d,xs));ns.add(n);largest=max(largest,len(str(c)))
            count,found=run(a,b,c,xs);ts[count]+=1
            if found:
                hits.append([row['index'],n,a,str(b),str(c),list(map(str,xs)),list(map(str,found))])
    print(json.dumps(dict(primitive=len(seen),parametersN=sorted(ns),maxCDigits=largest,coordinateCounts=dict(ts),extra=hits),separators=(',',':')))
