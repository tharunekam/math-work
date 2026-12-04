"""Verify an exact reflected-periodic high cap and extract its strand map."""
from collections import defaultdict
from fractions import Fraction
import json
import sys
from boundary import PACKET, cap

def caps_by_source(C):
    return {(C-a)%8:(a,b) for a,b in PACKET}

def crossing_interface(phase,B,sink=0):
    """Freeze exactly the original arcs with at least one endpoint larger than B."""
    assert B>=36
    table=caps_by_source(phase)
    F=[]
    # Any crossing edge meeting [0,B] has both ends at most B+36.
    for x in range(B+37):
        a,b=table[x%8];y=x+a-b
        if min(x,y)<=B<max(x,y):
            assert min(x,y)>=0
            F.append((x,y))
    available_out=set(range(B+1))-{a for a,b in F}
    assert sink in available_out
    missing_out=available_out-{sink}
    missing_in=set(range(B+1))-{b for a,b in F}
    # Only fixed edges with S<=2B meet centers accessible to variable arcs.
    fixed=defaultdict(Fraction)
    for a,b in F:
        if a+b<=2*B:fixed[a+b]+=Fraction(1,a-b)
    return missing_out,missing_in,{s:-v for s,v in fixed.items() if v}

def validate(C,edges,crossing_B=None,sink=0):
    table=caps_by_source(C)
    if crossing_B is None:
        base=cap(C,sink);required_out=set(base['required_out']);required_in=set(base['required_in'])
        targets={};cap_hi=C+5
    else:
        required_out,required_in,targets=crossing_interface(C,crossing_B,sink);cap_hi=crossing_B
    edges=[tuple(e) for e in edges]
    assert len(edges)==len(required_out)==len(required_in)
    assert {a for a,b in edges}==required_out and {b for a,b in edges}==required_in
    values=defaultdict(Fraction)
    for a,b in edges:
        assert 0<=a<=cap_hi and 0<=b<=cap_hi and a!=b
        values[a+b]+=Fraction(1,a-b)
    assert {s:v for s,v in values.items() if v}==targets
    nxt=dict(edges)
    def successor(u):
        if u in nxt:return nxt[u]
        a,b=table[u%8];v=u+a-b
        assert (max(u,v)>crossing_B if crossing_B is not None else (u-C+a)//8>=0)
        return v
    # At every return to canonical representative r=3 the original y=C-u
    # advances by 48. The two outgoing tours advance by -24 and -16.
    # Representatives a margin of 100 beyond the cap cannot return to cap:
    # their within-tour excursions are bounded by 48.
    margin=max(cap_hi,C)+100
    begin=(margin-C+100)//8+1
    mapping={};all_seen=set();cap_seen=set()
    for j in range(6):
        k=-6*begin+j
        u=C-(3+8*k)
        seen=set()
        while True:
            if u==sink:
                label='sink'
                break
            y=C-u; r=y%8
            if u>margin and r in (0,1):
                mod=3 if r==0 else 2
                label=f'down{r}.{((y-r)//8)%mod}'
                break
            assert u>=0 and u not in seen,'cycle reached from an incoming strand'
            seen.add(u)
            if u in nxt:cap_seen.add(u)
            u=successor(u)
        assert seen.isdisjoint(all_seen)
        all_seen.update(seen);mapping[f'up3.{j}']=label
    assert len(set(mapping.values()))==6
    assert sink in set(v for u,v in edges) or sink not in required_in
    assert cap_seen==required_out, 'a finite internal directed cycle remains'
    return dict(C=C,sink=sink,crossing_B=crossing_B,cap_arcs=len(edges),max_offset=cap_hi,
        exact_slot_cover=True,exact_midpoint_residues=True,no_finite_cycles=True,
        incoming_to_terminal=mapping)

if __name__=='__main__':
    if sys.argv[1]=='interface':
        p,B=map(int,sys.argv[2:4]);a,b,s=crossing_interface(p,B)
        print(json.dumps(dict(phase=p,B=B,required_out=sorted(a),required_in=sorted(b),
            prescribed_residues={k:str(x) for k,x in s.items()}),indent=2))
    else:
        d=json.load(open(sys.argv[1]))
        print(json.dumps(validate(d['C'],d['edges'],d.get('crossing_B'),d.get('sink',0)),indent=2))
