import json, sys
rows = [json.loads(line) for line in open(sys.argv[1])]
checks = 0
for row in rows:
    p,d,S = row["p"], row["delta"], row["witness"]
    sq = {x*x%p for x in range(p)}
    assert len(S) == len(set(S)) == row["optimum"]
    assert all((x*x-4*d)%p not in sq for x in S)
    for c in range(1,p):
        v = sorted(x*c%p for x in S)
        m = len(v)
        v += [x+p for x in v]
        assert all(2*k <= min(p,v[i+k-1]-v[i]+3) for i in range(m) for k in range(1,m+1))
        checks += m*m
print(len(rows), checks)
