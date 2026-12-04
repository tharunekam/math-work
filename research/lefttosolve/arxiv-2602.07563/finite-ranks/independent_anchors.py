"""Independent checks of the integer evaluator and Routh anchor at a supplied rank.
Run beside the built finite_rank executable: python independent_anchors.py 11 12.
Uses the rational, literal triangular equations rather than any cleared-pivot update."""
from fractions import Fraction as F
from math import comb,gcd
from pathlib import Path
from subprocess import run
import json,sys
from replay import literal

def independently(k):
    exe=Path(__file__).with_name("finite_rank");d=k*(k-1)//2
    rows=[]
    for m,n in [(k,k),(k,k+1),(k+4,k+7),(2*k,5*k)]:
        p=list(map(int,run([exe,"--poly",str(k),str(m),str(n)],check=True,text=True,capture_output=True).stdout.split()))
        assert len(p)==d+1
        for t in range(d+1):
            u=F(-t,7);cur=0
            for v in reversed(p):cur=cur*u+v
            assert cur/p[0]==literal(k,m,n,u)
        # Routh on (t+1)^d P((t-1)/(t+1)), exact positive scalings of rows.
        A=[sum(p[i]*sum((-1)**(i-b)*comb(i,b)*comb(d-i,j-b)
                for b in range(max(0,j-d+i),min(i,j)+1)) for i in range(d+1)) for j in range(d+1)][::-1]
        a=A[::2];b=A[1::2];b+=[0]*(len(a)-len(b));assert a[0]>0 and b[0]>0
        for __ in range(d-1):
            nxt=[b[0]*x-a[0]*y for x,y in zip(a[1:],b[1:])]+[0]
            assert nxt[0]>0
            g=gcd(*nxt);a,b=b,[v//g for v in nxt]
        rows.append({"board":[m,n],"literal_recurrence_points":d+1,"strict_positive_Routh_pivots":d+1})
    return {"rank":k,"boards":rows,"method":"literal rational recurrence at determining points; separate Routh count at unit radius"}
if __name__=='__main__':print(json.dumps([independently(int(k)) for k in sys.argv[1:]],indent=2))
