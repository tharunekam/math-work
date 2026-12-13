import itertools, math, json
from collections import Counter
from sympy import factorint

def mul(u,v):
    a,b=u;c,d=v
    return a*c-b*d,a*d+b*c

def N(z): return z[0]**2+z[1]**2

def prod(seq):
    z=(1,0)
    for v in seq:z=mul(z,v)
    return z

def mask(b,ws):
    A=[];B=[]
    for word in itertools.product(range(3),repeat=b):
        x=y=0
        for k,(u,v) in zip(word,ws):
            if k==1:x+=u;y+=v
            elif k==2:x-=v;y+=u
        (B if sum(k!=0 for k in word)%2 else A).append((x,y))
    (A if len(A)>len(B) else B).pop()
    return A,B

def search():
    all_results=[]
    for b in range(3,6):
        generic={3:64,4:524,5:3766}[b]
        rows=[]; rejected=Counter()
        for T in range(-250,251):
            gs=[(T-j,-(j*j+1)) for j in range(1,b+1)]
            norms=list(map(N,gs))
            if any(math.gcd(*g)!=1 or n<=1 or n%2==0 for g,n in zip(gs,norms)):
                rejected['not_primitive_odd']+=1;continue
            if any(math.gcd(x,y)!=1 for x,y in itertools.combinations(norms,2)):
                rejected['not_private']+=1;continue
            P=math.prod(norms)
            ws=[prod(gs[:j]+gs[j+1:]) for j in range(b)]
            A,B=mask(b,ws)
            if len(A)!=len(B) or len(A)!=len(set(A)) or len(B)!=len(set(B)) or set(A)&set(B):
                rejected['not_disjoint_injective']+=1;continue
            if max(map(N,A+B))>=P:
                rejected['not_subperiod']+=1;continue
            K=set(); maxpin=0
            for x,y in A:
                d=[(x-u)**2+(y-v)**2 for u,v in B]
                K.update(d);maxpin=max(maxpin,max(Counter(d).values()))
            assert math.gcd(*K)==1
            h=0
            for v in sorted(K):h=(1000003*h+v)%((1<<127)-1)
            rows.append(dict(T=T,n=len(A),K=len(K),P=str(P),hash=str(h),maxpin=maxpin,prime_blocks=[list(map(int,factorint(x))) for x in norms]))
        all_results.append(dict(b=b,generic=generic,rejected=dict(rejected),valid=len(rows),edges=sum(r['n']**2 for r in rows),min_K=min((r['K'] for r in rows),default=None),extra_merger_cases=sum(r['K']<generic for r in rows),rows=rows))
    return all_results
if __name__=='__main__':print(json.dumps(search(),separators=(',',':')))
