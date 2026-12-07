from itertools import combinations
from math import comb
import json

def cuts():
    result = {"graph_orders":[], "graphs":0, "neighborhoods":0, "cut_tests":0,
        "distinct_width_neighborhoods":0,"cuts_tight":0,"positive_cut_tests":0,
        "positive_cuts_tight":0,"heterogeneous_positive_tests":0,"heterogeneous_positive_tight":0}
    first=None
    for n in range(1,7):
        edges=list(combinations(range(n),2))
        count=1 << len(edges)
        result["graphs"]+=count
        result["graph_orders"].append([n,count])
        for code in range(count):
            adj=[0]*n
            for j,(x,y) in enumerate(edges):
                if code >> j & 1: adj[x]|=1<<y; adj[y]|=1<<x
            cliques=[M for M in range(1<<n) if all((M & ~(1<<z)) & ~adj[z]==0 for z in range(n) if M>>z&1)]
            for v,S in enumerate(adj):
                result["neighborhoods"]+=1
                I=max((J for J in cliques if J & ~S==0),key=int.bit_count)
                m=I.bit_count()
                outside=[x for x in range(n) if ((S & ~I)>>x)&1]
                N=len(outside)
                rows=[adj[x]&I for x in outside]
                mixed=len({x.bit_count() for x in rows})>1
                result["distinct_width_neighborhoods"]+=mixed
                D=max((sum(not((row>>i)&1) for row in rows) for i in range(n) if I>>i&1),default=0)
                B=[0]*(m+1)
                for J in range(1<<n):
                    if J & ~I: continue
                    j=J.bit_count()
                    B[j]=max(B[j],sum(not(J & ~row) for row in rows))
                for d in range(m+1):
                    for s in range(m):
                        lhs=N*(comb(d,s+1)+(m-d)*comb(d,s))
                        rhs=comb(m,s+1)*B[s+1]+m*D*comb(d,s)
                        assert lhs<=rhs
                        result["cut_tests"]+=1
                        result["cuts_tight"]+=lhs==rhs
                        if lhs>0:
                            result["positive_cut_tests"]+=1
                            result["positive_cuts_tight"]+=lhs==rhs
                            if mixed:
                                result["heterogeneous_positive_tests"]+=1
                                result["heterogeneous_positive_tight"]+=lhs==rhs
                                if lhs==rhs and first is None:
                                    first=dict(n=n,edge_mask=code,vertex=v,pins=I,present_masks=rows,D=D,
                                               r=s+1,d=d,B=B[s+1],lhs=lhs,rhs=rhs)
    result["first_mixed_tight"]=first
    return result

if __name__=="__main__": print(json.dumps(cuts(),indent=2))
