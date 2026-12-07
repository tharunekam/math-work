"""Verify a stated raw/target pair and independently recover each isolated signed row."""
from math import gcd
from pathlib import Path
import sys

def ghost(values):
    a=[0]
    for n in range(1,len(values)):a.append(n*values[n]-sum(values[j]*a[n-j] for j in range(1,n)))
    return a

def inspect(p):
    _,raw,signed=p.read_text().splitlines()
    a=[1]+[1 if x=='+' else -1 for x in raw]
    c=[1]+[{'+':1,'-':-1,'0':0}[x] for x in signed]
    H=len(a)-1
    parity=[1]+[0]*H
    for w in range(1,10):
        for i in range(w,H+1):parity[i]^=parity[i-w]
    assert parity==list(map(abs,c))
    anf=[int(v<0)for v in a]
    for i in range(H.bit_length()):
        for j in range(H+1):
            if (j>>i)&1:anf[j]^=anf[j^(1<<i)]
    assert max((j.bit_count() for j,x in enumerate(anf) if x),default=0)<=3
    g,h=ghost(a),ghost(c);diff=[y-x for x,y in zip(g,h)]
    assert all(diff[n]==0 for n in range(1,H+1)if gcd(n,210)==1)
    print("exact cubic first row and rough target through",H)
    for w in (2,3,5,7):
        cap=H//w
        r=[1]+[0]*cap;q=[0]*(cap+1)
        def fill(n):
            if n>cap:return True
            z=-sum(r[j]*q[n-j] for j in range(1,n))
            for x in (-1,1):
                r[n]=x;q[n]=z+n*x
                if gcd(n,210)==1 and w*q[n]!=diff[w*n]:continue
                if fill(n+1):return True
            return False
        ok=fill(1)
        print("weight",w,"exists",ok,"word",''.join('+' if x==1 else '-' for x in r[1:]) if ok else '')
        if not ok:return False
    return True
if __name__=='__main__':assert inspect(Path(sys.argv[1]))
