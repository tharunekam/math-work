"""Independent chord construction, rank assignments and mixed Gram tests on 94 rows."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from math import prod
import sympy as sp
import thirteen_multi_algebra as algebra
from thirteen_two_eleven import hall
from audit_238_ranks import chord,incidence
from audit_238_geometry import raw_chords,gram

@lru_cache(None)
def wide(p,v):
    if p.is_zero:return True
    if p.degree()==0:return False
    q=p.sqf_part()
    q=q.exquo(q.gcd(sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)))
    return q.count_roots(0,sp.QQ(3,5))>0

def circular(J,K,b):
    _,adj=incidence(J,K)
    for i in range(13):
        if len(adj[i])!=1:continue
        p=[i]
        while len(set(adj[p[-1]])-set(p))==1:
            p.extend(set(adj[p[-1]])-set(p))
        if len(p)!=8 or any(len(adj[c])!=2 for c in p[1:-1]):continue
        turns={((v-u)%13<(w-u)%13,b[adj[v][0]]) for u,v,w in zip(p,p[1:],p[2:])}
        if len(turns)==1:return True
    return False

def quartet_choices(raw,rr,cap):
    reps={}
    for t,p in sorted(raw.items(),key=lambda data:(len(data[1]),tuple(sorted(data[1].items())))):
        a,b=rr[t];assert a==b
        reps.setdefault(a,tuple(sorted(p.items())))
    qs=[]
    for q in combinations(range(13),4):
        edges=[chord(i,j) for i,j in combinations(q,2)]
        if all(t in raw for t in edges):continue
        opts=[]
        for t in edges:
            if t in raw:opts.append([tuple(sorted(raw[t].items()))]);continue
            a,b=rr[t]
            if not all(k in reps for k in range(a,b+1)):break
            opts.append([reps[k] for k in range(a,b+1)])
        if len(opts)!=6:continue
        j=prod(map(len,opts))
        if j<=cap:qs.append((j,sum(max(map(len,o)) for o in opts),q,opts))
    return sorted(qs,key=lambda d:d[:3])

def classify(J,K,b,r,branch_counts):
    if circular(J,K,b):return 'circle'
    raw=raw_chords(J,K,b);n=len(set(b)-{0})
    check=algebra.unary if n==1 else algebra.test
    eqs=algebra.model(r,raw)
    if eqs is None or check(eqs)==[]:return 'fixed'
    if check(eqs+hall(r,raw))==[]:return 'Hall'
    groups=defaultdict(list)
    for t,g in raw.items():groups[tuple(sorted(g.items()))].append(t)
    groups=list(groups.values())
    ranges=[range(max(r[t][0] for t in group),1+min(r[t][1] for t in group)) for group in groups]
    cap=16 if n==1 else 4
    for assignment in product(*ranges):
        rr=dict(r)
        for group,k in zip(groups,assignment):
            for t in group:rr[t]=k,k
        E=algebra.model(rr,raw)
        if E is None or check(E)==[]:
            branch_counts['fixed']+=1;continue
        for _,_,_,choices in quartet_choices(raw,rr,cap):
            alternatives=tuple(sorted({gram(p) for p in product(*choices)}))
            if () in alternatives or alternatives in E:continue
            E.append(alternatives)
            if check(E)==[]:break
        if check(E)!=[]:return 'unresolved'
        branch_counts['mixed']+=1
    return 'rank assignments'

def run():
    algebra.possible=wide
    algebra.factors.cache_clear()
    path=Path(__file__).resolve().parents[1]/'global_forcing'/'two_three_eight_ranks.txt'
    counts=Counter();branches=Counter();opened=[];by_graph={}
    for s in path.read_text().splitlines():
        tag,payload,_,data=s.split()
        if tag=='shape':
            J=tuple(map(int,payload[:-1].split(',')));K=tuple(i for i in range(13) if int(data)>>i&1)
            by_graph[J,K]=Counter();continue
        b=tuple(map(int,payload))
        r={(i,k):tuple(map(int,data[2*(6*i+k-1):2*(6*i+k)])) for i in range(13) for k in range(1,7)}
        reason=classify(J,K,b,r,branches)
        counts[reason]+=1;by_graph[J,K][reason]+=1
        if reason=='unresolved':opened.append((J,K,payload))
    for key,stats in by_graph.items():print(key,sorted(stats.items()))
    print('words',sorted(counts.items()),'rank branches',sorted(branches.items()))
    print('unresolved graph-word keys',opened)
    assert len(by_graph)==13 and sum(counts.values())==94 and not opened
if __name__=='__main__':run()
