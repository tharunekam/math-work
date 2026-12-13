import itertools as it, math, json, hashlib
from collections import Counter
from functools import reduce

def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def pairs(b,k):
    # k shifted pairs; k=0 is one reflection, k=-1 is disjoint intervals.
    if k==-1: return [(2*j,2*j+1) for j in range(b)]
    return [(-j,j) for j in range(1,b-k+1)]+[(1-(b+2+j),1+(b+2+j)) for j in range(k)]

def calc(sides,k):
    b=len(sides); ab=pairs(b,k); roots=sum([list(x) for x in ab],[])
    assert len(set(roots))==2*b
    M=math.lcm(*range(1,max(roots)-min(roots)+1))
    Qpoly=[[M*M*u*v,-M*(u+v),1] for u,v in ab]
    basis=[reduce(conv,(Qpoly[j] for j in range(b) if j!=i),[1]) for i in range(b)]
    # Every coefficient of every norm difference is bounded by 4 max(q-1)^2 S^2.
    S=sum(sum(map(abs,x)) for x in basis); B=4*(max(sides)-1)**2*S*S
    T=[1+M*(max(roots)+2),1+M*(B+max(roots)+2)]
    Q=[[(t-M*u)*(t-M*v) for u,v in ab] for t in T]
    P=list(map(math.prod,Q)); W=[[p//x for x in qq] for p,qq in zip(P,Q)]
    assert all(math.gcd(x,y)==1 for qq in Q for x,y in it.combinations(qq,2))
    assert min(Q[0])>2*(max(sides)-1) and T[1]>B+1
    assert all(2*sum((q-1)*w for q,w in zip(sides,ww))<p for p,ww in zip(P,W))
    DS=[list(it.product(range(1-q,q),repeat=2)) for q in sides]
    ij=list(it.combinations_with_replacement(range(b),2))
    # Count actual labels, and independently count Gram classes in each label.
    labels=[set(),set()]; gram_by_label={}; active_labels=set(); active_gram=set(); words=0
    for d in it.product(*DS):
        if sum(x+y for x,y in d)%2==0: continue
        words+=1
        g=tuple((d[i][0]*d[j][0]+d[i][1]*d[j][1]) for i,j in ij)
        ls=[]
        for ww,vals in zip(W,labels):
            x=sum(w*u for w,(u,v) in zip(ww,d)); y=sum(w*v for w,(u,v) in zip(ww,d)); L=x*x+y*y
            vals.add(L); ls.append(L)
        gram_by_label.setdefault(ls[1],set()).add(g)
        if k==1 and d[-1]!=(0,0):
            active_labels.add(ls[1]); active_gram.add(g)
    if k==1: assert len(active_labels)==len(active_gram)
    n=math.prod(q*q for q in sides)//2
    assert all(math.gcd(*s)==1 for s in labels)
    # Every odd difference is attained after trimming one zero corner if all sides odd.
    assert words==(math.prod((2*q-1)**2 for q in sides)-1)//2
    direct=[]
    if n<=512:
        for ww,ls in zip(W,labels):
            A=[]; C=[]
            for z in it.product(*[list(it.product(range(q),repeat=2)) for q in sides]):
                if all(q%2 for q in sides) and not any(x or y for x,y in z): continue
                pt=(sum(w*x for w,(x,y) in zip(ww,z)),sum(w*y for w,(x,y) in zip(ww,z)))
                (A if sum(x+y for x,y in z)%2==0 else C).append(pt)
            assert len(A)==len(C)==n and len(set(A+C))==2*n
            vals=set(); hist=[]
            for AA,BB in [(A,C),(C,A)]:
                h=Counter()
                for x,y in AA:
                    c=Counter((x-u)**2+(y-v)**2 for u,v in BB)
                    vals.update(c); h[max(c.values())]+=1
                hist.append(sorted(h.items()))
            assert vals==ls; direct.append(hist)
    return dict(sides=sides,shifted=k,n=n,words=words,actual=list(map(len,labels)),gram=sum(map(len,gram_by_label.values())),merger_labels=sum(len(v)>1 for v in gram_by_label.values()),active_labels=len(active_labels),active_gram=len(active_gram),direct=direct,edges=2*n*n if direct else 0,sha256=hashlib.sha256(('\n'.join(map(str,sorted(labels[1])))+'\n').encode()).hexdigest())

if __name__=='__main__':
    cases=[(2,2,2),(3,3,2),(2,2,2,2),(3,2,2,2),(3,3,3),(2,2,2,2,2),(4,3,2)]
    print(json.dumps([calc(q,k) for q in cases for k in [-1,0,1,2]],separators=(',',':')))
