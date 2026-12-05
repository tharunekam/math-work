"""Exact finite sanity checks for TranslatedMatchings.md (standard Python)."""
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict

def b3(A):
    return len(set(map(sum, combinations_with_replacement(A, 3)))) == len(A)*(len(A)+1)*(len(A)+2)//6

def check(P, Q):
    S = {a+b:(a,b) for a,b in combinations(P,2)}
    T = {a+b:(a,b) for a,b in combinations(Q,2)}
    M,N = len(S),len(T)
    L,K = max(P)-min(P),max(Q)-min(Q)
    D = {b-a for a,b in combinations(sorted(P+Q),2)}
    zfib = defaultdict(list)
    for s,t in product(S,T):
        zfib[s-t].append((s,t))
    cap = min(len(P),len(Q))//2
    for F in zfib.values():
        assert len(F) <= cap
        assert len({a for s,t in F for a in S[s]}) == 2*len(F)
        assert len({a for s,t in F for a in T[t]}) == 2*len(F)
        assert not ({abs(s-u) for (s,t),(u,v) in combinations(F,2)} & D)
    count = 0
    for H in [1,2,3,5,11,25,50,100,1000]:
        for q in [1,2,3,5]:
            F = defaultdict(list)
            for s,t in product(S,T):
                F[((s-min(S))//H,(t-min(T))//H,s-t,s%q)].append((s,t))
            B = (2*L//H+1)*(2*K//H+1)*(2*H-1)*q
            assert len(F) <= B
            rich = [v for v in F.values() if 2*B*len(v)>=M*N]
            mass = sum(map(len,rich))
            assert 2*mass >= M*N
            assert 2*len({v[0][0]-v[0][1] for v in rich})*cap >= M*N
            for v in rich:
                assert max(s for s,t in v)-min(s for s,t in v)<H
                assert len({s%q for s,t in v})==1
            count+=1
    return count

def tags(n):
    X=[0]
    for i in range(1,n):
        x=X[-1]+1
        while not b3(X+[x]):
            x+=1
        X.append(x)
    return X

def plant(patterns):
    B=1+3*max(max(p) for p in patterns)
    X=iter(tags(sum(map(len,patterns))))
    Xs=[[next(X) for _ in p] for p in patterns]
    Z=max(max(x) for x in Xs)
    C=10*B*(Z+1)
    D=100*C
    blocks=[]
    for j,(P,U) in enumerate(zip(patterns,Xs)):
        base=D*4**j
        blocks.append(tuple(sorted([v for p,x in zip(P,U) for v in (base+C+B*x,base+3*C-B*x+p)])))
        assert all(2*base+4*C+p in {a+b for a,b in combinations(blocks[-1],2)} for p in P)
    assert b3(sorted(sum(blocks,())))
    return blocks

def main():
    checks=cases=0
    for k in range(4,8):
        for A in combinations(range(18),k):
            if not b3(A):
                continue
            for m in range(2,k-1):
                for P in combinations(A,m):
                    Q=tuple(a for a in A if a not in P)
                    checks+=check(P,Q)
                    cases+=1
    print('small partitions',cases,'fiber checks',checks)
    A=(0,3,8,27,52,92,110,232,338,490,705,887,1188)
    for P in combinations(A,6):
        Q=tuple(a for a in A if a not in P)
        checks+=check(P,Q)
    print('plus witness splits',checks)
    for patterns in [[(0,1,2),(0,1,2)],[(0,3,17),(0,3,17),(0,3,17)],[(0,1,3,7,9),(0,1,3,7,9)]]:
        P=plant(patterns)
        print('planted',patterns,'block lengths',[len(x) for x in P], 'max',max(map(max,P)))
        for i,j in combinations(range(len(P)),2):
            check(P[i],P[j])

if __name__ == "__main__":
    main()
