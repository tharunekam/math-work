import json, sys

def verify(p, delta, D):
    D = set(D)
    targets = set()
    count = 0
    def emit(M, N):
        nonlocal count
        assert N not in targets and (N[0]*N[3]-N[1]*N[2])%p == delta
        a,b,c,d = M
        assert N in (M,(b,-a%p,d,-c%p),(a,(a+b)%p,c,(c+d)%p),(a,(b-a)%p,c,(d-c)%p))
        targets.add(N)
        count += 1
    for a in range(1,p):
        d=delta*pow(a,-1,p)%p
        if (a+d)%p not in D: continue
        for b in range(p):
            M=(a,b,0,d)
            emit(M,M);emit(M,(b,-a%p,d,0))
    for c in range(1,p):
        inv=pow(c,-1,p)
        for a in range(p):
            matching={}
            def matrix(t):
                d=(t-a)%p
                return (a,(a*d-delta)*inv%p,c,d)
            def augment(source, seen):
                t,k=source
                for u in (t,(t+c)%p,(t-c)%p):
                    if u in seen or matrix(u) in targets:continue
                    seen.add(u)
                    if u not in matching or augment(matching[u],seen):
                        matching[u]=source;return True
                return False
            for t in sorted(D):
                for k in range(2):assert augment((t,k),set()),(p,delta,D,c,a,t,k)
            assert len(matching)==2*len(D)
            for u,(t,k) in matching.items():emit(matrix(t),matrix(u))
    n=p*(p-1)*len(D)+p*sum((a+delta*pow(a,-1,p))%p in D for a in range(1,p))
    assert count==2*n
    return n

cases=0; total=0
for line in open(sys.argv[1]):
    j=json.loads(line);p=j['p'];delta=j['delta']
    for k in ('witness','mixed_witness'):
        D=j[k];assert len(D)==len(set(D));n=verify(p,delta,D)
        assert n==j["mass" if k=="witness" else "mixed_mass"]
        assert len(D)==j["optimum" if k=="witness" else "mixed_optimum"]
        if k=='mixed_witness':assert any((t*t-4*delta)%p in {x*x%p for x in range(p)} for t in D)
        cases+=1; total+=2*n
        if p==61:print(p,delta,k,len(D),n)
print('cases',cases,'physical marked targets',total)
