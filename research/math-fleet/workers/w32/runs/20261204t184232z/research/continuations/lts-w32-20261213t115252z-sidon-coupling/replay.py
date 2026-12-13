"""Independent exact replay: direct word products, vector histograms, grouped automata."""
import itertools, json, math
from collections import Counter

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]**2+a[1]**2
D={'triangle':[(0,0),(1,0),(0,1)],'line':[(0,0),(1,0),(2,0)],'sidon':[(0,0),(1,0),(0,1),(2,2)],'square':[(0,0),(1,0),(0,1),(1,1)]}
def count(q,k):
    v=[0]*(4 if q==3 else 3);v[-1]=1
    for _ in range(k):
        if q==3:
            o,z1,z2,z3=v;v=[3*o+2*z1+4*z2+6*z3,o,z1,z2+z3]
        else:
            o,z2,z4=v;v=[7*o+10*z2+12*z4,o,z2+z4]
    return sum(v)
def case(as_,name,proper):
    k=len(as_);C=D[name];q=len(C);p=[a*a+1 for a in as_];P=math.prod(p)
    W=[]
    for j in range(k+1):
        w=(1,0)
        for l,a in enumerate(as_):w=mul(w,(a,1 if l<j else -1))
        W.append(w)
    A=[]
    for word in itertools.product(range(q),repeat=k):
        if proper and any(x==y for x,y in zip(word,word[1:])):continue
        terms=[mul(C[t],W[j]) for j,t in enumerate(word)]
        A.append(tuple(map(sum,zip(*terms))))
    n=len(A);B=[(x+W[k][0],y+W[k][1]) for x,y in A]
    assert len(set(A+B))==2*n
    V=Counter((x-u,y-v) for x,y in A for u,v in B)
    H=Counter()
    for vec,f in V.items():H[norm(vec)]+=f
    maxA=minB=0;minA=n;maxB=0;minB=n
    for x,y in A:
        h=Counter((x-u)**2+(y-v)**2 for u,v in B);maxA=max(maxA,max(h.values()));minA=min(minA,len(h))
    for u,v in B:
        h=Counter((x-u)**2+(y-v)**2 for x,y in A);maxB=max(maxB,max(h.values()));minB=min(minB,len(h))
    G=0;hash_=0
    for l in sorted(H):G=math.gcd(G,l);hash_=(hash_*1000003+l+H[l])%2305843009213693951
    R2=max(map(norm,A+B));sep=all(len({((x-u)+a*(y-v))%m for x,y in C for u,v in C})==q*(q-1)+1 for a,m in zip(as_,p))
    predicted=count(q,k) if proper and sep else (q*(q-1)+1)**k
    if sep: assert len(V)==predicted
    side=math.ceil(math.sqrt(2*n))+2
    pts=sorted(itertools.product(range(-side,side+1),repeat=2),key=lambda a:(norm(a),*a))
    ga=[a for a in pts if sum(a)%2==0][:n];gb=[a for a in pts if sum(a)%2==1][:n]
    gridK=len({(x-u)**2+(y-v)**2 for x,y in ga for u,v in gb})
    return dict(as_=as_,name=name,proper=proper,n=n,edges=n*n,K=len(H),V=len(V),predictedV=str(predicted) if sep else None,primitive=G==1,gcd=str(G),P=str(P),R2=str(R2),subperiod=R2<P*P,maxA=maxA,minA=minA,maxB=maxB,minB=minB,gridK=gridK,hash=str(hash_))
if __name__=='__main__':
    cases=[]
    for a in [[6,6,6],[6,6,6,6],[6,6,6,6,6],[6,10,54,1004],[6,10,54,1004,10006]]:
        for name in ['sidon','square','triangle','line']:cases.append(case(a,name,True))
    for a in [[6,6,6,6],[6,10,54,1004]]:
        for name in ['sidon','square','triangle','line']:cases.append(case(a,name,False))
    for a in [[6,6,6,6,6,6],[6,10,54,1004,10006,6]]:
        for name in ['sidon','triangle']:cases.append(case(a,name,True))
    for c in cases:c['as']=c.pop('as_')
    print(json.dumps(dict(cases=cases,automata=[dict(q=q,counts=[str(count(q,k)) for k in range(15)]) for q in [3,4]]),separators=(',',':')))
