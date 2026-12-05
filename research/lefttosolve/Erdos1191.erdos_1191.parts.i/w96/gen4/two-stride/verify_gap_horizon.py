"""Check perfect-gap completion of a finite Sidon prefix for small horizons."""
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt


def differences(points):
    pairs = [(b-a, b) for a, b in combinations(sorted(points), 2)]
    assert len({d for d, _ in pairs}) == len(pairs)
    return dict(pairs)


def cyclic_points(p):
    M = p*(p-1)
    g = next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)}) == p-1)
    return [x for x in range(M) if x % p == pow(g,x,p)]


def forbidden(points, d):
    sums = {a+b for a,b in combinations_with_replacement(points,2)}
    bad = {s-j for s in points for j in (0,d)}
    bad.update(y-s-j for y in sums for s in points for j in (0,d))
    bad.update((y-j)//2 for y in sums for j in (0,d,2*d) if (y-j)%2==0)
    bad.update(s+j-i for s in points for j in (0,d) for i in (0,d,2*d))
    return bad


def test(N, F, B):
    p = next(p for p in range(3,3*N+10) if p**3 >= N*N
             and all(p%i for i in range(2,isqrt(p)+1)) and p*(p-1)>N)
    M=p*(p-1)
    ruler=cyclic_points(p)
    best_holes=N+1
    for cut in range(M):
        block={(v+cut)%M for v in ruler}
        hits=sum(d<=N for d in differences(block))
        if N-hits<best_holes:
            best,best_holes=block,N-hits
    assert 2*M*best_holes <= 2*M*(N//p+N//(p-1))+N*(N+1)
    old= set(differences(F))
    removed={b for d,b in differences(best).items() if d in old}
    assert len(removed) <= comb(len(F),2)
    u=M+2*B+1
    pts=F|{u+v for v in best-removed}
    holes=N-sum(d<=N for d in differences(pts))
    assert holes <= best_holes+len(removed)*(4*isqrt(N)+8)
    additions=0
    for d in range(1,N+1):
        if d in differences(pts):
            continue
        bad=forbidden(pts,d)
        m=len(pts)
        P=m*(m+1)//2
        assert len(bad)<=2*m*P+3*P+8*m
        # Check equivalence against direct pair-sum detection on a finite range.
        for x in range(B+1,B+51):
            trial=pts|{x,x+d}
            independent=(len(trial)==m+2 and
                         len({a+b for a,b in combinations_with_replacement(trial,2)})
                         ==comb(m+3,2))
            assert independent==(x not in bad)
        x=next(x for x in range(B+1,B+len(bad)+2) if x not in bad)
        pts.update((x,x+d))
        additions+=1
    assert all(d in differences(pts) for d in range(1,N+1))
    assert {x for x in pts if x<=B}==F
    assert additions <= holes
    return N,p,len(removed),holes,additions,len(pts),max(pts)


if __name__ == "__main__":
    print("N p removed initial_holes repairs final_size max_mark")
    for N in (4,8,12,20,32,64,100,128):
        print(*test(N,{0,1,4,10},12))
