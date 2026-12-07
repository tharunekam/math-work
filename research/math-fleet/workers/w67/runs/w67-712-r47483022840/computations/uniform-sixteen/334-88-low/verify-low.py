"""Exact row-degree projection for the E334/A88 boundary."""
from math import comb
import json


def distributions(n,lower,arcs,forks,prefix=()):
    if n==0:
        if arcs==0 and forks==0: yield prefix
        return
    if arcs<n*lower or arcs>15*n: return
    q,r=divmod(arcs,n)
    if (n-r)*comb(q,2)+r*comb(q+1,2)>forks: return
    for d in range(lower,min(15,q)+1):
        yield from distributions(n-1,d,arcs-d,forks-comb(d,2),prefix+(d,))


def main():
    bounds={}
    one=[]
    for h in range(18,27):
        total=0;least=16
        for p in distributions(16,0,88,226-h):
            total+=1
            for i,d in enumerate(p):
                rest=sorted(x-1 for j,x in enumerate(p) if i!=j)
                for b in range(16-d):
                    cost=comb(d,2)+sum(rest[:15-d-b])
                    if cost<=43:
                        least=min(least,b)
                        if b==1 and (not i or d!=p[i-1]): one.append((p,d,cost))
                        break
        bounds[h]=[total,least]
    assert all(bounds[h][1]>=2 for h in range(19,27))
    assert one==[((4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7),6,43),
                ((4,4,4,5,5,5,5,5,5,5,6,7,7,7,7,7),5,43)]
    print(json.dumps({"row_partitions_and_minimum_blank_degree":bounds,
                      "one_blank_exceptions":one},indent=2))


if __name__=="__main__":main()
