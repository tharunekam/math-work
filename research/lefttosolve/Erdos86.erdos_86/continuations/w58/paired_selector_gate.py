"""Count all two-block twist truth tables and test their addable-site matchings."""
from collections import defaultdict, Counter
from itertools import combinations
import json
from paired_star_obstruction import quadratic


def table(n):
    q=[quadratic(x,n//2) for x in range(1<<n)]
    slopes=[sum((q[x]^q[x^(1<<i)])<<i for i in range(n)) for x in range(1<<n)]
    edges=[(x,x^(1<<i),slopes[x]>>i&1) for x in range(1<<n) for i in range(n) if not x>>i&1]
    grouped=defaultdict(list)
    for t in range(1,(1<<(1<<n))-1):
        mask=0
        for x,y,u in edges:
            p=(t>>x)&1
            if (t>>y)&1==p:mask|=1<<(2*u+p)
        grouped[mask].append(t)
    return slopes,grouped


def graph_test(n, rows):
    vacant=False
    for i,j in combinations(range(n),2):
        for x in range(1<<n):
            if x&((1<<i)|(1<<j)):continue
            s=((rows[x]>>i)&1)+((rows[x]>>j)&1)+((rows[x^(1<<i)]>>j)&1)+((rows[x^(1<<j)]>>i)&1)
            if s==4:raise ValueError('a signature missed a full square')
            vacant |= s==0
    if not vacant:raise ValueError('a signature predicted a vacancy that is absent')
    available={}
    for x in range(1<<n):
        if x.bit_count()%2:continue
        available[x]=[]
        for i in range(n):
            if (rows[x]>>i)&1:continue
            y=x^(1<<i)
            if not any(((rows[x]>>j)&(rows[y]>>j)&(rows[x^(1<<j)]>>i)&1) for j in range(n) if j!=i):
                available[x].append(y)
    mate={}
    def add(x,seen):
        for y in available[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mate or add(mate[y],seen):mate[y]=x;return True
        return False
    for x in available:add(x,set())
    if len(mate)*2==len(rows):raise ValueError('perfect matching of individually addable edges')
    return len(rows)//2-len(mate)


def check(a,b):
    su,ga=table(a);sv,gb=table(b);n=a+b;types=0;cases=0;hist=Counter()
    for ta,alist in ga.items():
        for tb,blist in gb.items():
            full=any((ta>>(2*(1-p)+q))&(tb>>(2*(1-q)+p))&1 for p in range(2) for q in range(2))
            vacant=any((ta>>(2*p+q))&(tb>>(2*q+p))&1 for p in range(2) for q in range(2))
            if full or not vacant:continue
            types+=1
            for q in alist:
                for p in blist:
                    rows=[(su[x]^((-((p>>y)&1))&((1<<a)-1)))|((sv[y]^((-((q>>x)&1))&((1<<b)-1)))<<a) for y in range(1<<b) for x in range(1<<a)]
                    hist[graph_test(n,rows)]+=1;cases+=1
    return {'A':a,'B':b,'nonconstant_gate_pairs':((1<<(1<<a))-2)*((1<<(1<<b))-2),
            'square_free_positive_vacancy_signature_pairs':types,'actual_graphs_replayed':cases,
            'perfect_matching_deficiency_histogram':dict(sorted(hist.items()))}


if __name__=='__main__':
    print(json.dumps([check(2,2),check(4,2)],indent=2,sort_keys=True))
