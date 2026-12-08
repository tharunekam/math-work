from itertools import combinations
from math import comb, gcd
import json, sys
Q=81

def enc(a):
    return sum((v%3)*3**i for i,v in enumerate(a[:4]))
def dec(a):
    return [(a//3**i)%3 for i in range(4)]
def mul(a,b):
    w=[0]*7
    for i,u in enumerate(dec(a)):
        for j,v in enumerate(dec(b)):w[i+j]+=u*v
    for i in range(6,3,-1):
        w[i-4]+=w[i]; w[i-3]-=w[i]
    return enc(w)
M=[[mul(a,b) for b in range(Q)] for a in range(Q)]
S=[[enc([u-v for u,v in zip(dec(a),dec(b))]) for b in range(Q)] for a in range(Q)]
squares={M[a][a] for a in range(1,Q)}
ns=min(set(range(1,Q))-squares)
assert len(squares)==40
for a in range(1,Q):assert M[a].count(1)==1
for g in range(2,Q):
    pw=[1]
    for i in range(79):pw.append(M[pw[-1]][g])
    if len(set(pw))==80 and M[pw[-1]][g]==1:break
else:raise AssertionError('no primitive root')

def norm(f,x,y):return S[M[x][x]][M[ns][M[y][y]]] if f else M[x][y]
def dist(f,a,b):return norm(f,S[a//Q][b//Q],S[a%Q][b%Q])

def canonical(E,h):
    return min(tuple(sorted(((x-a)*m)%h for x in E)) for m in (1,3,9,27) for a in E)

def grade(h):
    assert 80%h==0 and h>=7
    vals=[pw[i*(80//h)] for i in range(h)]
    cells=[{},{}]
    for f in range(2):
        b=Q if f else Q+1
        assert dist(f,0,b)==1
        for p in range(Q*Q):
            a,c=dist(f,0,p),dist(f,b,p)
            if a and c:cells[f].setdefault((a,c),[]).append(p)
        assert max(map(len,cells[f].values()))<=2
    total=0; reps=0; covered=0; nodes=[0,0]; cases=[]; maxcap=[0,0]
    # The orbit consists of exactly the palettes obtained by scaling and Frobenius.
    for tail in combinations(range(1,h),6):
        E=(0,)+tail
        total+=1
        if E!=canonical(E,h):continue
        orbit={tuple(sorted(((x-a)*m)%h for x in E)) for m in (1,3,9,27) for a in E}
        assert len(orbit)*h%7==0
        covered+=len(orbit)*h//7;reps+=1
        P={vals[x] for x in E}
        for f in range(2):
            C=[p for a in P for b in P for p in cells[f].get((a,b),())]
            n=len(C);maxcap[f]=max(maxcap[f],n)
            assert n<=98 and len(set(C))==n
            adj=[0]*n
            for i in range(n):
                for j in range(i):
                    if dist(f,C[i],C[j]) in P:adj[i]|=1<<j;adj[j]|=1<<i
            def search(rem,need):
                nodes[f]+=1
                if not need:return True
                if rem.bit_count()<need:return False
                # Degree pruning preserves every clique of size need.
                old=-1
                while rem!=old:
                    old=rem;cur=rem
                    while cur:
                        bit=cur&-cur;cur-=bit;i=bit.bit_length()-1
                        if (adj[i]&rem).bit_count()<need-1:rem^=bit
                    if rem.bit_count()<need:return False
                # Branch on maximum degree; include or exclude, no heuristic rejection.
                while rem.bit_count()>=need:
                    cur=rem; best=-1;v=-1
                    while cur:
                        bit=cur&-cur;cur-=bit;i=bit.bit_length()-1
                        d=(adj[i]&rem).bit_count()
                        if d>best:best=d;v=i
                    rem^=1<<v
                    if search(rem&adj[v],need-1):return True
                return False
            if search((1<<n)-1,12):cases.append([f,sorted(P)])
    assert total==comb(h-1,6) and covered==comb(h,7)
    return dict(order=h,primitive=g,nonsquare=ns,normalized=total,representatives=reps,palettes=covered,nodes=nodes,maxcap=maxcap,large=cases)
if __name__=='__main__':
    for h in map(int,sys.argv[1:]):print(json.dumps(grade(h),sort_keys=True),flush=True)
