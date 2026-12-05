from itertools import combinations
from collections import Counter
from functools import lru_cache
import json

N=10
RED={(0,1),(0,4),(0,6),(1,2),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,5),(2,6),(2,7),(3,4),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,9),(6,7),(7,8),(8,9)}
def pairs(U):
    if not U:
        yield ()
        return
    x,*rest=U
    for j,y in enumerate(rest):
        for suffix in pairs(rest[:j]+rest[j+1:]):
            yield ((x,y),)+suffix
W=tuple(range(10))
E=tuple(combinations(W,2))
def cliques(S,c):
    return [v for v in combinations(W,S) if all((e in RED)==c for e in combinations(v,2))]
def evaluate():
    F,H=cliques(3,True),cliques(3,False)
    assert not cliques(5,True) and not cliques(5,False)
    tri=[F,H]
    d=[{e:sum(set(e)<=set(t) for t in l) for e in E} for l in tri]
    match_hist=Counter()
    for m in pairs(list(W)):
        t=tuple(sum(not any(set(e)<=set(u) for e in m) for u in fam) for fam in tri)
        assert t==tuple(len(fam)-sum(dp[e] for e in m) for fam,dp in zip(tri,d))
        match_hist[t]+=1
    assert sum(match_hist.values())==945
    assert min(min(t) for t in match_hist)>=4
    local=[]
    for p in E:
        u,w=p
        def cell(c,a,b):return d[c][tuple(sorted((a,b)))]
        left=sum(cell(0,u,v)*cell(1,w,v)+cell(0,w,v)*cell(1,u,v) for v in W if v not in p)
        right=(len(F)-4-d[0][p])*(len(H)-4-d[1][p])
        local.append(right-left)
    assert min(local)>=0
    def mask(V):return sum(1<<v for v in V)
    cl=[[mask(u) for u in fam] for fam in tri]
    @lru_cache(None)
    def sums(pin,val):
        if pin==1023:
            a,b=(sum((val&u) in (0,u) for u in fam) for fam in cl)
            return (1,a,b,(a-1)*(b-1))
        free=1023^pin
        v=free&-free
        return tuple(a+b for a,b in zip(sums(pin|v,val),sums(pin|v,val|v)))
    stats=[{'faces':0,'negative_mean_F':0,'negative_mean_H':0,'negative_product':0,'minimum_scaled_margins':[999999]*3} for _ in range(11)]
    for pin in range(1024):
        v=pin
        while True:
            z,a,b,prod=sums(pin,v)
            t=stats[pin.bit_count()]
            t['faces']+=1
            for j,(field,x) in enumerate(zip(('negative_mean_F','negative_mean_H','negative_product'),(a-z,b-z,prod))):
                t[field]+=x<0;t['minimum_scaled_margins'][j]=min(t['minimum_scaled_margins'][j],x)
            if v==0:break
            v=(v-1)&pin
    bad=[x for x in range(1024) if sums(1023,x)[1:3]==(0,0)]
    assert 31 in bad and 992 in bad
    return {'vertices':10,'red_edges':sorted(RED),'is_5_5_avoider':True,'triangle_counts':[len(F),len(H)],'all_945_matching_histogram':{str(k):v for k,v in sorted(match_hist.items())},'minimum_local_codegree_margin':min(local),'faces_by_pinned_count':stats,'complete_colorings_missing_both':bad,'two_planted_classes':[list(range(5)),list(range(5,10))]}
if __name__=='__main__': print(json.dumps(evaluate(),indent=2))
