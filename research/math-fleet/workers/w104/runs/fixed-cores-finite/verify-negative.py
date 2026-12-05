"""Check actual six-input fibres and classify every residual negative-power case."""
import json,gzip,sys
from pathlib import Path
from math import gcd
from collections import Counter
from verify import check_mod,power,named
def check(path,limit):
    seen=set()
    for line in gzip.decompress(path.read_bytes()).decode().splitlines():
        n,s,low,b,*xs,trial=line.split();n,s,low=int(n),int(s),int(low)
        b=int(b,16);xs=[int(v,16) for v in xs]
        assert len(xs)==len(set(xs))==6 and all(0<=x<2**n for x in xs)
        p=check_mod(n,low);d=2**n-1-s
        assert gcd(d,2**n-1)==1
        assert all(power(x,d,p)^power(x^1,d,p)==b for x in xs)
        assert (n,s) not in seen
        seen.add((n,s))
    expected=set();classes=Counter();exceptions=[]
    for s in range(5,limit+1,2):
        if s%3==0:continue
        T=2*s-2
        bound=2*T*T*(2*T-3)+23
        n=12
        while 2**(n//2)<bound:
            M=2**n-1
            if gcd(s,M)!=1:classes['nonunit']+=1
            elif (label:=named(n,(-s)%M)):
                exceptions.append([n,s,label]);classes['standard']+=1
            else:expected.add((n,s))
            n+=2
    assert expected==seen,sorted(expected^seen)[:12]
    classes['six_input_fibres']=len(seen)
    return {'checked':True,'max_abs_core':limit,'counts':dict(classes),'named':exceptions}
if __name__=='__main__': print(json.dumps(check(Path(sys.argv[1]),int(sys.argv[2])),indent=2))
