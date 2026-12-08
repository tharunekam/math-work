#!/usr/bin/env python3
"""Recompute complete difference dictionary and exact Proth witnesses independently of GMP search."""
import hashlib,json,math,pathlib
from verify_full_shell_stabilization import cap

def least_factor(n):
    for q in range(2,math.isqrt(n)+1):
        if n%q==0:return q
    return n

def direct_dictionary(B):
    K=cap(B); fs=[0,1]
    while len(fs)<=K: fs.append(fs[-2]+fs[-1])
    S={fs[i]+fs[j]**2 for i in range(2,K+1) for j in range(2,K+1) if (fs[i]%2 or fs[j]%2)}
    # independent exact membership via translated sets (no sorted-window enumeration)
    return [d for d in range(-B,B+1,2) if any(h+d in S for h in S)]

def run():
    path=pathlib.Path(__file__).parent
    lines=(path/'full-shell-proth-search.log').read_text().splitlines()
    records=[]
    for B,line in zip((128,256,512),lines,strict=True):
        ds=direct_dictionary(B); divs={d:least_factor(abs(d-1)) for d in ds if d not in (0,2)}
        P=math.lcm(2*(B+1),*divs.values()); A=P-1; E=A*A-2; Q=P*E; b=Q-A
        e,k,a,tried=map(int,line.split()); m=(k<<e)+1
        assert 0<k<1<<e and k%2==1 and math.gcd(b,Q)==1 and m%Q==b and m>B+E
        assert pow(a,(m-1)//2,m)==m-1 # deterministic Proth criterion, not a PRP
        for d in ds:
            q=m if d==0 else E if d==2 else divs[d]
            assert 1<q<m*m-d and (m*m-d)%q==0
        payload=json.dumps(ds,separators=(',',':')).encode()
        records.append(dict(B=B,K=cap(B),even_differences=len(ds),dictionary_sha256=hashlib.sha256(payload).hexdigest(),e=e,k=str(k),a=a,root_digits=len(str(m)),root_sha256=hashlib.sha256(str(m).encode()).hexdigest(),modulus_digits=len(str(Q)),tried=tried,proper_divisor_checks=len(ds),verdict='PASS'))
    print(json.dumps(records,indent=2))
if __name__=='__main__':run()
