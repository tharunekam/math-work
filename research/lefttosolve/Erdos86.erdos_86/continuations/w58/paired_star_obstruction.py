"""Replay paired quadratic rows, the matching, exact star optima and axis witnesses."""
from itertools import combinations
import json


def quadratic(x, pairs):
    parity_pairs = sum(((x >> (2*p)) & 3).bit_count() % 2 for p in range(pairs))
    linear = sum((x >> (2*p+1)) & 1 for p in range(pairs))
    return (linear + parity_pairs*(parity_pairs-1)//2) % 2


def build(a,b):
    n=a+b; A=(1<<a)-1
    base=[]; graph=[]; matches=[]
    for x in range(1<<n):
        u=x&A; v=x>>a; qa=quadratic(u,a//2); qb=quadratic(v,b//2)
        active = sum((qa^quadratic(u^(1<<i),a//2))<<i for i in range(a))
        active |= sum((qb^quadratic(v^(1<<j),b//2)^qa)<<(a+j) for j in range(b))
        p = qa^(v.bit_count()%2)
        k = 2*p + ((active>>(2*p))&1)
        assert not (active>>k)&1
        base.append(active);graph.append(active|1<<k);matches.append(k)
    return base,graph,matches


def faces(n, graph):
    counts=[0]*5
    for i,j in combinations(range(n),2):
        for x in range(1<<n):
            if x&((1<<i)|(1<<j)):continue
            sides=((graph[x]>>i)&1)+((graph[x]>>j)&1)+((graph[x^(1<<j)]>>i)&1)+((graph[x^(1<<i)]>>j)&1)
            counts[sides]+=1
    return counts


def check_axes(a,b,base,graph,matches):
    n=a+b;counts=[]
    for i in range(n):
        targets=set();missing=0
        for x in range(1<<n):
            if x>>i&1 or graph[x]>>i&1:continue
            k=matches[x] if i<a else (1 if base[x]&2 else 0)
            dest=x^(1<<k);top=x^(1<<i)
            assert k!=i and (graph[x]>>k)&(graph[top]>>k)&(graph[dest]>>i)&1
            assert dest not in targets and dest>>i&1==0
            targets.add(dest);missing+=1
        counts.append(missing)
    return counts


def star_optimum(n, x, graph):
    """Enumerate every incident pattern by the independent-set recurrence."""
    full=(1<<n)-1;conflict=[0]*n;vacant=[0]*n
    for i,j in combinations(range(n),2):
        far=((graph[x^(1<<j)]>>i)&1)+((graph[x^(1<<i)]>>j)&1)
        if far in (0,2):
            table=conflict if far==2 else vacant
            table[i]|=1<<j;table[j]|=1<<i
    feasible=bytearray(1<<n);feasible[0]=1
    vacancies=bytearray(1<<n)
    for s in range(1,1<<n):
        bit=s&-s;i=bit.bit_length()-1;prev=s^bit
        feasible[s]=int(feasible[prev] and not bool(conflict[i]&prev))
        vacancies[s]=vacancies[prev]+(vacant[i]&prev).bit_count()
    old=(graph[x].bit_count(),-vacancies[full^graph[x]])
    best=max((s.bit_count(),-vacancies[full^s]) for s in range(1<<n) if feasible[s])
    ties = sum(1 for s in range(1<<n) if feasible[s] and s.bit_count()==best[0])
    return old,best,ties


def check(a,b,all_stars):
    n=a+b;base,graph,matches=build(a,b)
    for x,neighbors in enumerate(graph):
        assert neighbors.bit_count()==n//2+1
        assert matches[x]==matches[x^(1<<matches[x])]
        assert all((neighbors^(graph[x^(1<<i)]))&(1<<i)==0 for i in range(n))
    first,last=faces(n,base),faces(n,graph)
    assert first[0]==a*b*(1<<(n-4)) and not first[4]
    assert last[0]==(a-4)*b*(1<<(n-4)) and not last[4]
    if all_stars:
        for x in range(1<<n):
            old,best,ties=star_optimum(n,x,graph)
            assert old==best and ties==1
    return {'A':a,'B':b,'base_face_counts':first,'final_face_counts':last,
            'matched_absent_sites_by_axis':check_axes(a,b,base,graph,matches),
            'direct_lexicographic_star_patterns_checked':(1<<(2*n)) if all_stars else 0,
            'unique_star_maxima_verified':(1<<n) if all_stars else 0}


if __name__=='__main__':
    print(json.dumps([check(4,4,True),check(6,4,True),check(6,6,True),check(8,4,False)],indent=2,sort_keys=True))
