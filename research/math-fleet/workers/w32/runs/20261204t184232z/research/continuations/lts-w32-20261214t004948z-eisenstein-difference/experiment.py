import itertools, json, math
from collections import Counter
H=((0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1))
def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
def conj(x): return x[0]-x[1],-x[1]
def norm(x): return x[0]*x[0]-x[0]*x[1]+x[1]*x[1]
def power(x,n):
    y=(1,0)
    for _ in range(n): y=mul(y,x)
    return y
D=Counter(sub(a,b) for a in H for b in H)
def digest(values):
    h=14695981039346656037
    for v in sorted(values):
        for c in str(v)+'\n': h=((h^ord(c))*1099511628211)%(1<<64)
    return f'{h:016x}'
def case(b,g):
    Q=norm(g)
    w=[mul(power(g,j),power(conj(g),b-1-j)) for j in range(b)]
    A=[];B=[]
    for h in itertools.product(H,repeat=b):
        p=(0,0)
        for v,z in zip(w,h): p=add(p,mul(v,z))
        (B if p[0]%2 else A).append(p)
    assert len(set(A+B))==7**b
    (A if len(A)>len(B) else B).pop()
    assert len(A)==len(B)
    # Every odd physical difference word survives deletion, by the local certificate.
    vals=set(); widthsets={}; wordcount=0; forms=set()
    terms=[[mul(v,z) for z in D] for v in w]
    dz=list(D)
    for ix in itertools.product(range(19),repeat=b):
        p=(sum(terms[j][ix[j]][0] for j in range(b)),sum(terms[j][ix[j]][1] for j in range(b)))
        if p[0]%2==0: continue
        wordcount+=1
        L=norm(p); vals.add(L)
        active=[j for j in range(b) if dz[ix[j]]!=(0,0)]
        s=active[-1]-active[0]
        assert L%Q**(b-1-s)==0 and math.gcd(L//Q**(b-1-s),Q)==1
        widthsets.setdefault(s,set()).add(L)
        if b<=4:
            d=[dz[i] for i in ix]
            corr=[(sum(mul(d[j+k],conj(d[j]))[0] for j in range(b-k)),sum(mul(d[j+k],conj(d[j]))[1] for j in range(b-k))) for k in range(b)]
            forms.add(tuple(corr))
    assert sum(map(len,widthsets.values()))==len(vals)
    direct=0
    if b<=4:
        exact={norm(sub(a,c)) for a in A for c in B}
        assert exact==vals
        direct=len(A)*len(B)
    return dict(b=b,g=list(g),Q=Q,n=len(A),K=len(vals),generic=len(forms) if b<=4 else None,words=wordcount,direct=direct,width=[len(widthsets.get(s,())) for s in range(b)],gcd=math.gcd(*vals),hash=digest(vals))
CASES=[(b,g) for b in (2,3,4) for g in ((5,2),(6,1),(9,1),mul(mul((5,2),(6,1)),(7,3)))]+[(5,(5,2))]
if __name__=='__main__':
    assert sorted(Counter(D.values()).items())==[(1,6),(2,6),(4,6),(7,1)]
    print(json.dumps([case(b,g) for b,g in CASES],separators=(',',':')))
