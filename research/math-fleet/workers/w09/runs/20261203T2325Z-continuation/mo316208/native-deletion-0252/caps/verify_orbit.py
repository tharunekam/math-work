"""Verify a positively capped periodic graph and list its incoming-to-outgoing strand map."""
from collections import Counter,defaultdict
from fractions import Fraction

def certify(base,q,sink,prefix,period,allow_bad=False,*,expected_prefix=None):
    P=[tuple(e) for e in prefix];T=[tuple(e) for e in period];assert q>0 and all(a>=0 and b>=0 and a!=b for a,b in P+T)
    for word, expected in [(P,expected_prefix or {}),(T,{})]:
        sums=defaultdict(Fraction)
        for a,b in word:sums[a+b]+=Fraction(1,a-b)
        assert {s:w for s,w in sums.items() if w}==expected
    assert len(T)==q and len({a%q for a,b in T})==q and len({b%q for a,b in T})==q
    D=max(abs(a-b) for a,b in T);off={(base+a)%q:b-a for a,b in T};orbits=[];winds=[];rem=set(range(q));rep={};maxdisp=0
    while rem:
        u=min(rem);r=u;path=[];heights=[]
        while r in rem:
            rem.remove(r);path.append(r);heights.append(u);u+=off[r];r=u%q
        assert r==path[0];w=(u-r)//q;maxdisp=max(maxdisp,max(heights+[u])-min(heights+[u]));orbits.append(path);winds.append(w)
        if w:
            for i,x in enumerate(path):rep[x]=(len(winds)-1,heights[i])
    if not all(winds) or sum(winds)!=-1:
        if allow_bad:return dict(status='BAD_WIND',windings=winds)
        raise ValueError(winds)
    H0=max([base+max(v for e in T for v in e)]+[v for e in P for v in e]+[sink]);margin=H0+2*maxdisp+2*D+q;H=margin+3*maxdisp+3*D+q
    nxt={};incoming=Counter();outgoing=Counter()
    def insert(a,b):
        if a<=H:outgoing[a]+=1;nxt[a]=b
        if b<=H:incoming[b]+=1
    for a,b in P:insert(a,b)
    for j in range(max(0,H-base)//q+2):
        for a,b in T:insert(base+j*q+a,base+j*q+b)
    assert all(incoming[i]==1 and outgoing[i]==int(i!=sink) for i in range(H+1));assert all(nxt[i]-i==off[i%q] for i in range(H0+1,H+1))
    mapping={};covered=set()
    for oi,(cycle,w) in enumerate(zip(orbits,winds)):
        if w>=0:continue
        r=cycle[0];k=(margin-r)//q+1
        for turn in range(-w):
            u=r+q*(k+turn);start=(oi,((u-r)//q)%(-w));seen=set()
            while True:
                if u==sink:end=('sink',0);covered.add(u);break
                oj,h=rep[u%q]
                if u>margin and winds[oj]>0:end=(oj,((u-h)//q)%winds[oj]);break
                if u in seen:
                    if allow_bad:return dict(status='CAP_CYCLE',windings=winds)
                    raise ValueError('cap cycle')
                assert 0<=u<=H;seen.add(u)
                if u<=H0:covered.add(u)
                u=nxt[u]
            assert start not in mapping;mapping[start]=end
    assert len(set(mapping.values()))==len(mapping)
    if covered!=set(range(H0+1)):
        if allow_bad:return dict(status='CAP_CYCLE',windings=winds,uncovered=sorted(set(range(H0+1))-covered))
        raise ValueError('uncovered finite cycle')
    return dict(status='VERIFIED',period=q,upper_prefix_base=base,sink=sink,prefix_arcs=len(P),windings_inward=winds,windings_in_original_labels=[-w for w in winds],strands_in=sum(-w for w in winds if w<0),strands_out=sum(w for w in winds if w>0),trace_limit=H,covered_lower_offsets=H0+1,mapping={str(k):v for k,v in sorted(mapping.items())})
