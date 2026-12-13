from itertools import product,combinations
from random import Random
import json

def templates(p):
    X=list(product(range(p),repeat=2));N=len(X)
    def mask(S):return sum(1<<j for j,x in enumerate(X) if x in S)
    crosses=[mask({y for y in X if x[0]==y[0] or x[1]==y[1]}) for x in X]
    lines=[mask({x for x in X if x[d]==i}) for d in (0,1) for i in range(p)]
    rects=[]
    for x,u in combinations(range(p),2):
        for y,v in combinations(range(p),2):
            a=mask({(x,y),(u,v)});b=mask({(x,v),(u,y)})
            rects.extend(((a,b),(b,a)))
    return X,crosses,lines,rects

def uniform3():
    X,C,L,R=templates(3);N=len(X);S=range(1,1<<N);count=exact=0;found=[0,0,0]
    for A in S:
        a=A.bit_count()
        for B in S:
            b=B.bit_count();bad=sum((B&~C[j]).bit_count() for j in range(N) if A>>j&1)
            if 9*bad>=a*b and bad:continue
            count+=1;exact+=not bad
            def good(M,Q,k,sz,other):return (M&~Q).bit_count()**2*other<=k*k*bad*sz
            ok=[any(good(A,l,2,a,b) and good(B,l,2,b,a) for l in L),
                any((good(A,1<<j,3,a,b) and good(B,C[j],1,b,a)) or (good(B,1<<j,3,b,a) and good(A,C[j],1,a,b)) for j in range(N)),
                any(good(A,r,2,a,b) and good(B,s,2,b,a) for r,s in R)]
            assert any(ok),(A,B,bad)
            for i,v in enumerate(ok):found[i]+=v
    return dict(total_pairs=len(S)**2,eligible=count,zero_bad=exact,alternatives=found)

def weighted5(trials=5000):
    rng=Random(661);X,C,L,R=templates(5);N=len(X);eligible=exact=0;found=[0,0,0]
    for it in range(trials):
        typ=it%3
        if typ==0:U=V=rng.choice(L)
        elif typ==1:
            j=rng.randrange(N);U,V=1<<j,C[j]
            if rng.randrange(2):U,V=V,U
        else:U,V=rng.choice(R)
        A=[rng.randrange(1,101) if U>>j&1 else rng.randrange(0,3) for j in range(N)]
        B=[rng.randrange(1,101) if V>>j&1 else rng.randrange(0,3) for j in range(N)]
        a,b=sum(A),sum(B);bad=sum(A[j]*B[k] for j,k in product(range(N),repeat=2) if not(C[j]>>k&1))
        if 9*bad>=a*b and bad:continue
        eligible+=1;exact+=not bad
        def good(M,Q,k,sz,other):return sum(w for j,w in enumerate(M) if not(Q>>j&1))**2*other<=k*k*bad*sz
        ok=[any(good(A,l,2,a,b) and good(B,l,2,b,a) for l in L),
            any((good(A,1<<j,3,a,b) and good(B,C[j],1,b,a)) or (good(B,1<<j,3,b,a) and good(A,C[j],1,a,b)) for j in range(N)),
            any(good(A,r,2,a,b) and good(B,s,2,b,a) for r,s in R)]
        assert any(ok),(A,B,bad)
        for i,v in enumerate(ok):found[i]+=v
    return dict(trials=trials,eligible=eligible,zero_bad=exact,alternatives=found)
if __name__=='__main__': print(json.dumps(dict(uniform3=uniform3(),weighted5=weighted5()),indent=2))
