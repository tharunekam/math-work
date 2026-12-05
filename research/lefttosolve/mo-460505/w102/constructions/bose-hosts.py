"""Extend the Bose plane by consistent three-dimensional vector hosts, with a short cap.

The two originally unspecified orbit signs in each new host use a canonical orientation.
The search enforces all initial long supports and incidence with every translated Bose plane.
"""
from itertools import combinations, product
from pathlib import Path
import json,random

ROOT=Path(__file__).parent
rng=random.Random(460505)
fragment=json.loads(Path(globals().get('fragment_file',ROOT/'bose-fragment.json')).read_text())
zero=(0,)*7
s=(0,)*6+(1,)

def neg(v): return tuple(-x%3 for x in v)
def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
def sub(a,b): return add(a,neg(b))
def normalized(v): return min(v,neg(v))
PG=sorted({normalized(v) for v in product(range(3),repeat=7) if v!=zero})
index={v:i for i,v in enumerate(PG)}
def idx(v): return index[normalized(v)]
def bits(items): return sum(1<<i for i in set(items))
def names(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask-=low

def restline(i,j):
    return bits((idx(add(PG[i],PG[j])),idx(sub(PG[i],PG[j]))))

def line(i,j): return (1<<i)|(1<<j)|restline(i,j)

def secants(mask):
    f=0
    for i,j in combinations(names(mask),2): f|=restline(i,j)
    return f

seeds=[list(map(tuple,T)) for T in fragment['long_orbit_seeds']]
Q={tuple(row)+(t,) for row in fragment['sidon_rows'] for t in range(3)}
realized=bits(idx(sub(a,b)) for a,b in combinations(Q,2))
Gs=[]; holes=[]; base_ns=0
for tri in seeds:
    g=bits(idx(sub(a,b)) for a,b in combinations(tri,2));h=idx(add(add(*tri[:2]),tri[2]));g|=1<<h
    assert not g&base_ns
    base_ns|=g;Gs.append(g);holes.append(h)

options=[]
for n,g in enumerate(Gs):
    h=holes[n]; gs=list(names(g)); opp=[p for p in gs if p!=h]
    hosts={}
    for a in range(len(PG)):
        if 1<<a&g:continue
        H=g|1<<a
        for p in gs:H|=restline(p,a)
        if H in hosts:continue
        hosts[H]=False
        if H&base_ns!=g or H&realized!=g&realized:continue
        # Projected used directions lift in complete triples plus s itself; the previous
        # test thus enforces intersection with every coset of H, not only with H.
        hosts[H]=True
    choices=[]
    for H,ok in hosts.items():
        if not ok:continue
        for a in names(H&~g):
            for v in opp:
                triangle=g|line(a,h)|line(a,v)
                short=H&~triangle
                assert short.bit_count()==4
                choices.append((triangle&~g,short,secants(short),v,a))
    options.append(choices)

# Cross-secants are cached only for points encountered by the adaptive search.
from functools import lru_cache
restline=lru_cache(maxsize=200000)(restline)

def extend(rem, ns, short, forbidden, selected, best, budget):
    if len(selected)>len(best):
        best[:]=selected
        if len(best)>=36:return True
    if budget[0]<=0 or not rem:return False
    budget[0]-=1
    live={}
    for i in rem:
        live[i]=[o for o in options[i] if not ((o[0]&ns)|(o[0]&short)|(o[1]&ns)|(o[1]&forbidden)|(o[2]&short))]
    # Trying the hardest remaining host maximizes the chance of completing all 36.
    # If it is impossible under this branch, skip it and search for a largest partial placement.
    i=min(rem,key=lambda v:(len(live[v]) or 10**8,rng.random()))
    if not live[i]:return False
    choices=live[i];rng.shuffle(choices)
    choices.sort(key=lambda o:-(o[1]&short).bit_count())
    for n,snew,fs,v,a in choices[:5]:
        forbidden_next=forbidden|fs
        for p in names(snew&~short):
            for q in names(short):forbidden_next|=restline(p,q)
        if extend(rem-{i},ns|n,short|snew,forbidden_next,selected+[(i,v,a)],best,budget):return True
        if budget[0]<=0:break
    return False

if __name__=='__main__':
    import sys
    best=[]
    if len(sys.argv)>2:
        checkpoint=json.loads(Path(sys.argv[2]).read_text())
        best=[(h['initial_long_orbit'],idx(tuple(h['other_vertex_on_occupied_support'])),
              idx(tuple(h['third_vertex']))) for h in checkpoint['host_vertices']]
    for trial in range(int(sys.argv[1]) if len(sys.argv)>1 else 20):
        kept=[]
        if best and trial%12:
            kept=rng.sample(best,max(0,len(best)-rng.randint(4,12)))
        ns=base_ns; native=1<<idx(s); forbidden=0
        for i,v,a in kept:
            new,sh,fs,_,_=next(t for t in options[i] if t[3:]==(v,a))
            for u in names(sh&~native):
                for h in names(native):forbidden|=restline(u,h)
            ns|=new;native|=sh;forbidden|=fs
        if extend(set(range(36))-{i for i,_,_ in kept},ns,native,forbidden,kept,best,[30]):break
    result={'candidate_counts':[len(x) for x in options],'placed':len(best),
            'host_vertices':[{'initial_long_orbit':i, 'existing_hole':PG[holes[i]],
                'other_vertex_on_occupied_support':PG[v],'third_vertex':PG[a]} for i,v,a in best]}
    print(json.dumps(result,indent=2))
