"""Enumerate terminal permutations and neutral seed rows. No cap solver or full-cover search."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,permutations
from pathlib import Path
import json
from port_filter import Q,fronts,fixed

ROOT=Path(__file__).resolve().parent
K5=((0,1,2,3,4),(0,1,3,4,2),(0,2,1,4,3),(1,0,3,2,4),(1,2,4,0,3),(2,4,0,3,1))
Kdirect=((4,1,2,0,3),(4,2,1,3,0),(4,3,0,2,1),(4,1,2,3,0),(4,2,1,0,3),(4,3,0,1,2))
def sign(x):
    return sum(a>b for i,a in enumerate(x) for b in x[i+1:])%2
def circuit(v,w):
    j=0;seen=set()
    while j not in seen:
        seen.add(j);j=v[w[j]]
    return j==0 and len(seen)==len(w)
def cover_review():
    P=list(permutations(range(5)))
    swap=(1,0,2,3,4)
    Kall=K5+tuple(tuple(v[swap[j]] for j in range(5)) for v in K5)
    report={}
    for label,pop,closure in [('general',P,Kall),('direct',[w for w in P if w[0]==0],Kdirect)]:
        cmap={w:sum(circuit(v,w) for v in closure) for w in pop}
        assert min(cmap.values())>=1
        even=[w for w in pop if not sign(w)]
        candidate=sorted(set(sum(1<<i for i,w in enumerate(even) if circuit(v,w)) for v in P if not sign(v))-{0})
        full=(1<<len(even))-1
        missed=[]
        if label=='general':
            # Normalize one even V to identity by right translation, preserving coverage.
            first=sum(1<<i for i,w in enumerate(even) if circuit(tuple(range(5)),w))
            candidate.remove(first)
            for k in range(1,6):
                count=0
                for xs in combinations(candidate,k-1):
                    m=first
                    for x in xs:m|=x
                    count+=(m==full)
                missed.append([k,count]);assert count==0
        else:
            for k in range(1,3):
                count=0
                for xs in combinations(candidate,k):
                    m=0
                    for x in xs:m|=x
                    count+=(m==full)
                missed.append([k,count]);assert count==0
        report[label]={'family':closure,'W_count':len(pop),'coverage_multiplicity':dict(Counter(cmap.values())),'smaller_even_families_covering':missed}
    return report

def acyclic(es):
    g=dict(es);inc={b for a,b in es}
    if len(g)!=len(es) or len(inc)!=len(es):return False
    visit=set()
    for x in g.keys()-inc:
        while x in g:
            if x in visit:return False
            visit.add(x);x=g[x]
    return len(visit)==len(es)
def quartet_seed(C,s):
    z=s+10;slots,front=fronts(C);core=fixed(s)
    os=slots[0]-{a for a,b in core}-{z};ins=slots[1]-{b for a,b in core}
    graph=list(front.items())+core+[(z,('e',0)),(('e',4),('s',4))]
    assert acyclic(graph)
    q=[];need=defaultdict(list)
    for a in os:
        for b in ins:
            if a%2==C%2 and b%2!=C%2:need[a+b].append((a,b))
    for S,arcs in need.items():
        pair=defaultdict(list)
        for e,f in combinations(arcs,2):
            pair[Fraction(1,e[1]-e[0])+Fraction(1,f[1]-f[0])].append((e,f))
        rows=set()
        for k,terms in tuple(pair.items()):
            if k<0:
                for left in terms:
                    for right in pair.get(-k,()):
                        es=tuple(sorted((*left,*right)))
                        if len(set(es))==4:rows.add(es)
        q.extend((S,r) for r in rows if acyclic(graph+list(r)))
    q.sort()
    # Exhibit a few mutually slot-compatible neutral rows meeting the independent
    # integer-pole parity obligations, without attempting to complete the cap.
    delta=[sum(x%4==r for x in os)-sum(x%4==r for x in ins) for r in range(4)]
    ppar=sorted({1-r%2 for r in range(4) if delta[r]%2==0})
    def triples(eo,ei,p_parity,allfixed):
        out=[]
        for t,edges in ((p,[(a,2*p-a) for a in sorted(eo) if 2*p-a in ei and 2*p-a!=a]) for p in range(max(eo|ei)+1) if p%2==p_parity):
            weights={Fraction(1,b-a):(a,b) for a,b in edges}
            rows=set()
            for e,f in combinations(edges,2):
                h=weights.get(-Fraction(1,e[1]-e[0])-Fraction(1,f[1]-f[0]))
                if h is None:continue
                es=tuple(sorted((e,f,h)))
                if len(set(abs(b-a) for a,b in es))==3 and sum((b-a)%4==2 for a,b in es)==1:rows.add(es)
            out.extend((t,es) for es in rows if acyclic(allfixed+list(es)))
        return sorted(out,key=lambda x:(max(abs(b-a) for a,b in x[1]),x))
    seed=None
    for S,r in q:
        ex=[];base=graph+list(r);o=os-{a for a,b in r};i=ins-{b for a,b in r}
        for pp in ppar:
            ts=triples(o,i,pp,base)
            if not ts:break
            p,row=ts[0];ex.append([p,row]);base+=list(row);o-={a for a,b in row};i-={b for a,b in row}
        if len(ex)==len(ppar):
            seed={'odd_doubled_midpoint':S,'quartet':r,'integer_midpoint_primitive_rows':ex};break
    return {'C':C,'shift':s,'sink':z,'residual_slots_per_side':len(os),'raw_residual_imbalance_mod4_classes':delta,
            'mandatory_mixed_integer_midpoint_parities':ppar,'distinct_compatible_quartets':len(q),
            'quartet_centers':dict(sorted(Counter(S for S,_ in q).items())),'seed_only':seed}
if __name__=='__main__':
    report={'closure_family_review':cover_review(),'original_core_direct_examples':[quartet_seed(C,0) for C in (70,90,150)]}
    print(json.dumps(report,sort_keys=True))
