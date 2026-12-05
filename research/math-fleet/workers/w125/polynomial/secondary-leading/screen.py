from math import isqrt
from pathlib import Path
import json

def tests(a,t):
    b={4:8,10:5,20:2}[a]
    C=a*t
    s=len(str(abs(C)))+1
    N=b*10**s+C
    q,h=divmod(N,9)
    choices=[(q,h)] if h else [(q,0),(q-1,9)]
    out=[]
    for B,last in choices:
        ds=str(B).zfill(s)
        assert len(ds)==s
        prev=b
        I=0
        for digit in ds:
            d=int(digit)
            I=10*I+abs(prev-d)
            prev=d
        v=10*I+abs(prev-last)
        assert v>0 and (prev-last+C)%10==0
        if isqrt(5*v)**2==5*v: out.append((last,v))
    return out

def run(bound):
    memo={}
    for a in (4,10,20):
        hits=[]
        for t in range(-bound,bound+1):
            if t:
                good=tests(a,t)
                if good: hits.append((t,good))
        memo[a]=hits
        print(a,len(hits),hits[:20],flush=True)
    Path('leading-candidates.json').write_text(json.dumps({'bound':bound,'candidates':memo},separators=(',',':'))+'\n')
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]))
