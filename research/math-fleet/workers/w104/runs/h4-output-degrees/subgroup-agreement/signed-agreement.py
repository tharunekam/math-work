"""Compare the single-subgroup and signed inequalities at the degree-22 CRT family."""
from math import gcd

def bound(m,d,j):
    N=(1<<m)-1;a=1<<j
    h=gcd(d-a,N);g=gcd(d+a,N)
    return h*(h+1),h*(h+g),4*N

H,R,base,n=89,23,2047,22
N=(1<<n)-1
res=next(d for d in range(base) if d%89==1 and d%23==22)
residues={res*pow(2,j,base)%base for j in range(11)}
old=new=0
for v in residues:
    for d in range(v,N,base):
        if gcd(d,N)!=1:continue
        assert any(bound(11,d,j)[1]>bound(11,d,j)[2] for j in range(11))
        good=all(bound(m,d,j)[0]<=bound(m,d,j)[2] for m in (1,2,11,22) for j in range(m))
        old+=not good;new+=good
assert (old+new)//22==682 and old%22==new%22==0
print('eligible Frobenius orbits', (old+new)//22, 'already excluded by subfield agreement',old//22,'additional signed exclusions',new//22, flush=True)
