"""Check the interface independently using finite inward-offset Q with two cut shores."""
from fractions import Fraction
import json
from pathlib import Path
from port_filter import Q,M,fronts,fixed
from odd_relations import relations

def independent_front(C):
    # The interval begins at the upper boundary; j increases towards the lower bulk.
    out={};inc={}
    for j in range(200):
        for a,b in Q:
            u=C+8*j-a;v=C+8*j-b
            assert u not in out and v not in inc
            out[u]=v;inc[v]=u
    roof=C+9
    os={u for u in range(roof+1) if u not in out}
    ins={u for u in range(roof+1) if u not in inc}
    assert all(x in out and x in inc for x in range(roof+1,C+1000))
    # Use inward offsets as in the frozen generation-10 verify: original relative
    # coordinates up [-192,-184,-190,-182], down [-191,-183,-175].
    up=[C+j for j in (192,184,190,182)];down=[C+j for j in (191,183,175)]
    starts=[*ins,*up];ends=set(down)|os
    arcs={};target=set();seen=set()
    for start in starts:
        p=start
        while p not in ends:
            assert p in out and p not in seen
            seen.add(p);p=out[p]
        assert p not in target;target.add(p)
        a=start if start in ins else ('s',10+up.index(start))
        b=p if p in os else ('e',10+down.index(p))
        if a!=b:arcs[a]=b
    assert target==ends
    return [os,ins],arcs

def run():
    for C in range(26,92):assert fronts(C)==independent_front(C)
    for shift in range(72):
        # Four long arcs join to the lower record as distinct directed slots;
        # low4 needs a separate entrance and exit, which meet at the physical vertex.
        m=fixed(shift);assert {v for e in m for v in e if isinstance(v,tuple)}=={('s',2),('s',4),('e',1),('e',4)}
        for n in [130+shift,178+shift,229+shift]:
            def actual(v):return n-v if isinstance(v,int) else v[1]
            es=[(actual(u),actual(v)) for u,v in m]
            assert sum(Fraction(1,a*a-b*b) for a,b in es)==0
    # Verify the normalized support bound by an independent elementary elimination.
    allowed=[1,3,5,7,9,15,21,35,45]
    import itertools
    solutions=set()
    for co in itertools.product((-1,0,1),repeat=len(allowed)):
        if sum(x*(315//d) for x,d in zip(co,allowed))!=0:continue
        if sum(x*(1 if d%4==1 else -1) for x,d in zip(co,allowed))>0:
            solutions.add(tuple(sorted(x*d for x,d in zip(co,allowed) if x)))
    assert solutions=={tuple(sorted(e)) for _,e in relations(51)}
    assert all(9 in row and 45 in row for row in solutions)
    print(json.dumps({'Q_fronts_independently_reconstructed':66,'neutral_motif_cost_tests':216,'explicit_low4_cut_ports':['out2','out4','in1','in4'],'nonzero_flux_relations_span_le_51':sorted(solutions),'status':'pass'},sort_keys=True))
if __name__=='__main__':run()
