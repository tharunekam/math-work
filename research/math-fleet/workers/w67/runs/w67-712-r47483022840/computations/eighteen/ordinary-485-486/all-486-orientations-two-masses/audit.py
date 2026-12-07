"""Independently audit the exact cubic and quadratic certificates emitted by the solver."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
keys=list(combinations_with_replacement(range(3),3))
def audit(stdout,trace,expected):
    rows=[s.split()for s in stdout.splitlines()]
    assert len(rows)==len(expected)
    assert [tuple(map(int,s[1:4]))for s in rows]==expected
    assert all(len(s)==9 and s[0]=='closed' for s in rows)
    counts=Counter();forms=Counter();coordinates=Counter()
    for row in trace.splitlines():
        line=list(map(int,row.split()))
        assert len(line)==23
        n,i,j,w,*rest=line
        assert (n,i,j) in expected and 0<=w<3
        t=rest[:9];coeff=rest[9:];pol=dict(zip(keys,coeff,strict=True))
        assert min(t)>=0
        def v(a,b,c):return pol[tuple(sorted((a,b,c)))]
        u=(w+1)%3;q=(w+2)%3
        a,b,c,d=(v(u,u,u),v(u,u,q),v(u,q,q),v(q,q,q))
        assert min(a,d,a+b,d+c,a+2*b+c,d+2*c+b,a+3*b+3*c+d)>=0
        a,b,c=v(w,u,u),v(w,q,q),v(w,u,q)
        assert a>=0 and b>=0 and (c>=0 or a*b>=c*c)
        assert min(v(w,w,w),v(w,w,u),v(w,w,q))>=0
        counts[n,i,j]+=1;forms[tuple(coeff)]+=1;coordinates[tuple(t)]+=1
    assert all(counts[tuple(map(int,s[1:4]))]==int(s[8])for s in rows)
    return dict(pairs=len(expected),models=len({k[0]for k in expected}),triangles=sum(int(s[4])for s in rows),
                polar_decisions=sum(int(s[5])for s in rows),orientation_search_nodes=sum(int(s[6])for s in rows),
                positive_cardinality_prices=sum(int(s[7])for s in rows),
                exceptional_triangles=sum(forms.values()),distinct_lower_forms=len(forms),distinct_triangles=len(coordinates),
                lower_forms={' '.join(map(str,key)):val for key,val in sorted(forms.items())})
