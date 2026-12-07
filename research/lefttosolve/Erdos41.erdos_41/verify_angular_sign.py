from itertools import combinations_with_replacement, combinations
from collections import Counter
import math,json


def poly_product(*groups):
    w={0:1}
    for group in groups:
        n=Counter()
        for a,x in w.items():
            for b,y in group.items():n[a+b]+=x*y
        w=n
    return w


def run(row):
    sums=[sum(t) for t in combinations_with_replacement(row,3)]
    assert len(sums)==len(set(sums))
    cases=0;gap_labels=0;triples=0
    for left_cut,right_start in combinations(range(1,len(row)),2):
        left={a:(-1)**i*(i%7+1) for i,a in enumerate(row[:left_cut])}
        right={a:(-1)**(i//2)*(i%5+1) for i,a in enumerate(row[right_start:])}
        for u,v in [(left,right),(right,left)]:
            v2=sum(x*x for x in v.values());u2=sum(x*x for x in u.values())
            raw=poly_product(v,v,u)
            assert sum(x*x for x in raw.values())==u2*(2*v2**2-sum(x**4 for x in v.values()))
            triples+=len(raw)
        g=poly_product(right,{-a:x for a,x in left.items()})
        assert len(g)==len(right)*len(left) and all(d>0 for d in g)
        assert sum(x*x for x in g.values())==sum(x*x for x in left.values())*sum(x*x for x in right.values())
        cases+=1;gap_labels+=len(g)
    return {'sites':len(row),'rank_colorings':cases,'summed_cross_labels':gap_labels,
            'summed_colored_triple_labels':triples}

print(json.dumps({'examples':[run([0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]),
                             run([4**i for i in range(24)])],
                  'asymptotic_bayes_lower':'1/128'},indent=2))
