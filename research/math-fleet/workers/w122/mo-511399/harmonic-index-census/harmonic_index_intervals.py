"""Exact square sieve on initial and moving intervals around four prescribed inputs."""
from functools import lru_cache
from math import gcd,isqrt
from collections import Counter
import sys,gzip,json
sys.set_int_max_str_digits(0)
primes=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
sq={p:{i*i%p for i in range(p)}for p in primes}
@lru_cache(None)
def repeat(p,L):
    return ((1<<(p*((L+p-1)//p)))-1)//((1<<p)-1)
def interval(a,b,c,lo,L,known):
    keep=(1<<L)-1
    for p in primes:
        A,B,C=a%p,b%p,c%p
        s=lo%p
        pattern=sum(1<<j for j in range(p)if ((1+A*(s+j))*(1+B*(s+j))*(1+C*(s+j)))%p in sq[p])
        keep &= pattern*repeat(p,L)
        if keep.bit_count()<10:break
    new=[];exact=0
    while keep:
        bit=keep&-keep;keep^=bit;x=lo+bit.bit_length()-1
        if x in known:continue
        exact+=1;y=(1+a*x)*(1+b*x)*(1+c*x)
        if isqrt(y)**2==y:new.append(x)
    return exact,new

def merge(ranges):
    out=[]
    for lo,hi in sorted(ranges):
        lo=max(1,lo)
        if out and lo<=out[-1][1]+1:out[-1][1]=max(out[-1][1],hi)
        else:out.append([lo,hi])
    return out
if __name__=='__main__':
    seen=set();extra=[];count=verified=0;length=int(sys.argv[2]);window=int(sys.argv[3])
    for fn in sys.argv[1].split(','):
        for line in gzip.open(fn,'rt'):
            row=json.loads(line)
            for n,a,b,c,marks in row['models']:
                b,c=int(b),int(c);g=gcd(gcd(a,b),c);a//=g;b//=g;c//=g
                if (a,b,c) in seen:continue
                seen.add((a,b,c));marks=[int(x)*g for x in marks];known=set(marks)
                ranges=[(1,length)]+[(x-window,x+window)for x in marks]
                for lo,hi in merge(ranges):
                    count+=hi-lo+1; k,new=interval(a,b,c,lo,hi-lo+1,known);verified+=k
                    if new:extra.append([row['index'],n,a,str(b),str(c),list(map(str,marks)),list(map(str,new))])
    print(json.dumps(dict(primitive=len(seen),inputTests=count,exactSquareRoots=verified,extra=extra),separators=(',',':')))
