"""Independent exact audit: enumerate sets with at most one internal edge.
No deletion-rank recurrence, no theorem-dependent witnesses.
Run with Python 3.10+.
"""
from itertools import combinations, product
import json


def construct(r, directions):
    F = 3*r+2
    u,v=0,1
    t=lambda i:2+3*i
    x=lambda i:t(i)+1
    y=lambda i:t(i)+2
    s=lambda i:F+3*i
    p=lambda i:s(i)+1
    q=lambda i:s(i)+2
    E={tuple(sorted((u,v)))}
    def add(a,b): E.add(tuple(sorted((a,b))))
    for i in range(r):
        for a,b in [(u,x(i)),(v,y(i)),(t(i),x(i)),(t(i),y(i)),(s(i),p(i)),(s(i),q(i)),(p(i),u),(p(i),t(i)),(q(i),x(i))]:
            add(a,b)
        for j in range(r):
            if i!=j:add(x(i),y(j))
    for (i,j),rev in zip(combinations(range(r),2),directions):
        if rev:i,j=j,i
        add(p(i),q(j))
    return 6*r+2,F,E


def enumerate_one_edge(n,E,counts):
    """Partition every subset containing at most one edge by that edge."""
    nbr=[0]*n
    for a,b in E:nbr[a]|=1<<b;nbr[b]|=1<<a
    for a,b in E:assert not (nbr[a]&nbr[b])
    best={None:0,**{e:0 for e in E}}
    def visit(i,selected,size,unique):
        if i==n:
            counts['sets_with_at_most_one_edge']+=1
            best[unique]=max(best[unique],size)
            return
        visit(i+1,selected,size,unique)
        conflict=nbr[i]&selected
        if not conflict:
            visit(i+1,selected|(1<<i),size+1,unique)
        elif unique is None and conflict.bit_count()==1:
            visit(i+1,selected|(1<<i),size+1,(conflict.bit_length()-1,i))
    visit(0,0,0,None)
    return best


def run():
    counts=dict(graphs=0,ambient_rank_checks=0,ambient_edge_criticality_checks=0,core_rank_checks=0,core_cross_redundancy_checks=0,sets_with_at_most_one_edge=0)
    for r in range(1,5):
        for directions in product((False,True),repeat=r*(r-1)//2):
            n,F,E=construct(r,directions)
            B=enumerate_one_edge(n,E,counts)
            assert B[None]==2*r+1
            counts['ambient_rank_checks']+=1
            for e in E:
                assert B[e]==2*r+2,(r,directions,e,B[e])
                counts['ambient_edge_criticality_checks']+=1
            C=enumerate_one_edge(F,{(i,j) for i,j in E if j<F},counts)
            assert C[None]==r+1
            counts['core_rank_checks']+=1
            for i in range(r):
                for j in range(r):
                    if i==j:continue
                    e=tuple(sorted((3+3*i,4+3*j)))
                    assert C[e]<=r+1
                    counts['core_cross_redundancy_checks']+=1
            counts['graphs']+=1
    counts['passed']=True
    return counts

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
