"""Regenerate three witnesses separating consecutive stages of the real-fiber sieve."""
import json
from collections import Counter
from check import prepare

def example(m,poly,d):
    q,N,power,ratio,product,base,ordinary,tr,branches=prepare(m,poly)
    val=[power(x,d) for x in range(N+1)]
    def diff(x):return val[x]^val[x^1]
    A={diff(x) for x in ordinary}
    g={h:diff(x) for h,x in tr.items()}
    V=base-{0}-A-set(g.values())
    products=Counter()
    labels=[]
    for (h,k),groups in branches.items():
        if g[h]!=g[k]:continue
        p=diff(ratio(h,h^k));products[p]+=1
        labels.extend(diff(xs[0]) for xs in groups.values())
    full=Counter(diff(x) for x in range(0,N+1,2))
    votes={p:sum(ratio(p,b) in V for b in V) for p in products}
    return dict(ambient_degree=2*m,modulus=poly,exponent=d,base_image=len(A),trace_one_image=len(set(g.values())),available_endpoints=len(V),required_endpoints=len(labels),total_real_inputs=2*q+4*len(labels),maximum_real_before_noninitial=2*max((Counter(diff(x) for x in ordinary)+Counter(g.values())).values()),maximum_real=2*max(n for b,n in full.items() if b in base),deficient_product_classes={str(p):[2*products[p],v] for p,v in votes.items() if v<2*products[p]})
if __name__=='__main__':
    print(json.dumps([example(*e) for e in [(5,0x409,71),(6,0x1053,307),(7,0x4443,995)]],indent=2))
