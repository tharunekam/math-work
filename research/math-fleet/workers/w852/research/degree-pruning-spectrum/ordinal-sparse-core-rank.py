from itertools import product

checks=rankchecks=corechecks=layerchecks=sparse_assignments=candidate_checks=0
for n in (1,2,3,4):
    allv=(1<<n)-1
    for edges in range(1<<(n*n)):
        rows=[(edges>>(n*v))&allv for v in range(n)]
        for k in range(n+2):
            ranks=[n]*n
            layers=[allv]; S=allv; a=0
            while True:
                T=sum(1<<v for v in range(n) if S>>v&1 and (rows[v]&S).bit_count()>=k)
                if T==S: break
                for v in range(n):
                    if (S&~T)>>v&1: ranks[v]=a
                layers.append(T); S=T; a+=1
            checks+=1
            for b in range(n+1):
                U=sum(1<<v for v in range(n) if ranks[v]>=b)
                assert U==layers[min(b,len(layers)-1)]
                layerchecks+=1
            for v,r in enumerate(ranks):
                if r==n:
                    assert (rows[v]&S).bit_count()>=k; corechecks+=1
                else:
                    assert sum(1 for w in range(n) if rows[v]>>w&1 and ranks[w]>=r)<k
                    for b in range(r):
                        assert sum(1 for w in range(n) if rows[v]>>w&1 and ranks[w]>=b)>=k
                    rankchecks+=1
            if n<=3:
                for f in product(range(n+1), repeat=n):
                    candidate_checks+=1
                    ok=all(sum(1 for w in range(n) if rows[v]>>w&1 and f[w]>=f[v])>=k if f[v]==n else sum(1 for w in range(n) if rows[v]>>w&1 and f[w]>=f[v])<k for v in range(n))
                    if not ok: continue
                    sparse_assignments+=1
                    assert all((f[v]==n)==(ranks[v]==n) and ranks[v]<=f[v] for v in range(n))
print(dict(graph_threshold_cases=checks,layer_checks=layerchecks,finite_rank_checks=rankchecks,core_checks=corechecks,candidate_checks=candidate_checks,admissible_sparse_assignments=sparse_assignments))
