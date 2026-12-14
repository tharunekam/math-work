from collections import Counter
import itertools, json, math
from experiment import H,D,add,sub,mul,conj,norm,power,digest

def census(g,limit):
    Q=norm(g); B=conj(g); M=Counter({(0,0):1}); U=1; gp=(1,0); W={(0,0)}; rows=[]
    for b in range(1,limit+1):
        S=Counter(); terms=[(mul(gp,z),r) for z,r in D.items()]
        for p,m in M.items():
            p=mul(B,p)
            for z,r in terms:S[add(p,z)]+=m*r
        M=S; U*=7; gp=mul(gp,g)
        assert sum(M.values())==U*U
        E=sum(r*r for r in M.values()); labels={norm(z) for z in M if z[0]%2}
        direct=0
        if b<=4:
            old=power(g,b-1); W={add(mul(B,p),mul(old,h)) for p in W for h in H}
            assert len(W)==U
            A={p for p in W if p[0]%2==0}; C=W-A
            (A if len(A)>len(C) else C).pop()
            assert len(A)==len(C)==(U-1)//2
            assert {norm(sub(a,c)) for a in A for c in C}==labels
            direct=len(A)*len(C)
        # Exact count of ambient equal-difference quadruples by carry recursion is checked separately.
        rows.append(dict(Q=Q,b=b,U=U,n=(U-1)//2,vectors=len(M),energy=str(E),K=len(labels),gcd=math.gcd(*labels),direct=direct,hash=digest(labels)))
    return rows

if __name__=='__main__':
    print(json.dumps(census((3,1),6)+census((4,1),5),separators=(',',':')))
