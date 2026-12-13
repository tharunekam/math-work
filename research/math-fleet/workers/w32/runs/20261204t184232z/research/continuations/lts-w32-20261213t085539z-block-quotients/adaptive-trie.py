import itertools,json,math
from pathlib import Path
from independent_replay import C,mul,plus,dist

def build(case):
    name,slots,factors,signs,n,K,*_=case
    g=(1,0)
    for f in factors:g=mul(g,f)
    h=(g[0],-g[1]);D=slots[-1]
    def power(z,k):
        a=(1,0)
        for _ in range(k):a=mul(a,z)
        return a
    t=power(g,D);U=[];seen=set()
    for word in itertools.product(C[name],repeat=len(slots)-1):
        r=(0,0)
        for j,d in zip(slots[:-1],word):r=plus(r,mul(d,mul(power(g,j),power(h,D-j))))
        if r not in seen:seen.add(r);U.append(r)
    V=[plus(u,t) for u in U];assert len(U)==n
    return [v if s=='1' else u for u,v,s in zip(U,V,signs)],[u if s=='1' else v for u,v,s in zip(U,V,signs)]

class Node:
    def __init__(self,S,pi,p,iroot):
        self.n=len(S);self.children={}
        if self.n<=1:return
        groups={}
        for x,y in S:
            r=(x+iroot*y)%p;z=mul((x-r,y),(pi[0],-pi[1]));assert z[0]%p==z[1]%p==0
            groups.setdefault(r,[]).append((z[0]//p,z[1]//p))
        self.children={r:Node(T,pi,p,iroot) for r,T in groups.items()}

def compare(A,B,p):
    if min(A.n,B.n)==1:return max(A.n,B.n),0,1
    m={};b=0;nodes=1
    for a,X in A.children.items():
        for c,Y in B.children.items():
            k,d,nn=compare(X,Y,p);r=(a-c)%p;m[r]=max(m.get(r,0),k);b=max(b,d);nodes+=nn
    return sum(m.values()),b+int(len(A.children)==len(B.children)==p),nodes

def solve(case):
    name,slots,factors,signs,n,K,*_=case
    A,B=build(case);V=len({(a[0]-b[0],a[1]-b[1]) for a in A for b in B});assert V>=K
    results=[]
    for a,b in factors:
        p=a*a+b*b
        for pi in [(a,b),(a,-b)]:
            iroot=(-pi[0]*pow(pi[1],-1,p))%p;assert (iroot*iroot+1)%p==0
            l,bad,nodes=compare(Node(A,pi,p,iroot),Node(B,pi,p,iroot),p)
            beta=.5+1/(64*p**5)
            assert l<=V and l>=n and l+1e-8>=n**(2*beta)*p**(-(2*beta-1)*bad)
            results.append(dict(pi=pi,p=p,lower=l,bad=bad,nodes=nodes))
    return dict(name=name,n=n,slots=slots,factors=factors,K=K,actual_vectors=V,tries=results)
if __name__=='__main__':
    print(json.dumps([solve(c) for c in json.loads(Path('paired-input.json').read_text())],separators=(',',':')))
