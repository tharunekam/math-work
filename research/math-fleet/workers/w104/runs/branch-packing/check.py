"""Verify the two four-input outputs and their product against every derivative in small fields."""
from collections import Counter, defaultdict
from math import gcd

def prepare(m, poly):
    q=1<<m
    size=q*q
    order=size-1
    exp=[]
    log=[-1]*size
    x=1
    for i in range(order):
        assert log[x]==-1
        exp.append(x)
        log[x]=i
        x<<=1
        if x&size:x^=poly
    assert x==1
    def power(x,e):
        return exp[log[x]*e%order] if x else 0
    def quotient(x,y):
        return exp[(log[x]-log[y])%order] if x else 0
    def product(x,y):
        return exp[(log[x]+log[y])%order] if x and y else 0
    base={x for x in range(size) if power(x,q)==x}
    ordinary=[]
    trace_one={}
    branches=defaultdict(lambda:defaultdict(list))
    for x in range(0,size,2):
        trace=x^power(x,q)
        if not trace:ordinary.append(x);continue
        v=quotient(x,trace)
        h=quotient(1,power(v,q+1))
        if trace==1:trace_one[h]=x;continue
        hp=quotient(1,power(quotient(x^1,trace),q+1))
        branches[tuple(sorted((h,hp)))][trace].append(x)
    assert len(trace_one)==q//2
    assert all(len(ws)==2 and all(len(xs)==2 for xs in ws.values()) for ws in branches.values())
    return q,order,power,quotient,product,base,ordinary,trace_one,branches

def audit(m,poly):
    q,N,power,quotient,product,base,ordinary,trace_one,branches=prepare(m,poly)
    totals=Counter()
    first={}
    def count(label,d):
        totals[label]+=1
        first.setdefault(label,d)
    for d in range(1,N):
        if gcd(d,N)!=1:continue
        count('units',d)
        val=[power(x,d) for x in range(N+1)]
        def diff(x):
            return val[x]^val[x^1]
        base_counts=Counter(diff(x) for x in ordinary)
        g={h:diff(x) for h,x in trace_one.items()}
        both=base_counts+Counter(g.values())
        outside=base-{0}-set(both)
        labels=[]
        products=Counter()
        for (h,k),ws in branches.items():
            bins=[[diff(x) for x in xs] for xs in ws.values()]
            if g[h]!=g[k]:
                assert all(b not in base for rs in bins for b in rs)
                continue
            assert all(rs[0]==rs[1] and rs[0] in base for rs in bins)
            b,c=(rs[0] for rs in bins)
            expected=diff(quotient(h,h^k))
            assert product(b,c)==expected
            products[expected]+=1
            labels.extend((b,c))
            totals['collision_edges']+=1
        total=len(labels)//2
        actual=Counter(both)
        for b in labels:actual[b]+=2
        full=Counter(diff(x) for x in range(0,N+1,2))
        assert {b:n for b,n in full.items() if b in base}==dict(actual)
        if max(both.values())>2:continue
        count('passed_slices',d)
        if 2*q+8*total>4*(q-1):continue
        count('passed_mass',d)
        if len(labels)>len(outside):
            count('excluded_by_vertex_count',d)
            continue
        count('passed_vertex_count',d)
        if any(2*c>sum(quotient(p,b) in outside for b in outside) for p,c in products.items()):
            count('excluded_by_product_capacity',d)
            continue
        count('passed_product_capacity',d)
        if len(labels)!=len(set(labels)) or not set(labels)<=outside:
            count('excluded_by_exact_edge_labels',d)
        else:
            count('passed_all_real',d)
            assert max(actual.values())<=2
    print(f'm={m} totals={dict(totals)} first_exclusions={[(t,first[t]) for t in first if t.startswith("excluded")]}',flush=True)

if __name__=='__main__':
    for m,p in ((2,0x13),(3,0x43),(4,0x11d),(5,0x409),(6,0x1053)):
        audit(m,p)
