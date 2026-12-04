"""Reference high-cap interface for the reflected MO316208 modulus-eight packet."""
from fractions import Fraction
from collections import defaultdict
from pathlib import Path
import json
PACKET=((5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23))

def cap(C,sink=0):
    assert C>=24
    first_frozen=C-23
    last_unfilled=C+5
    # Translation j>=0, reflected about C. No j past 4 reaches this window.
    edges=[(C+8*j-a,C+8*j-b)for j in range(4) for a,b in PACKET]
    out={a for a,_ in edges};inc={b for _,b in edges}
    slots={(v,t)for v in range(last_unfilled+1)for t,S in [('out',out),('in',inc)]if v not in S}
    assert (sink,'out') in slots
    demand=slots-{(sink,'out')}
    # The frontier already marked the absent OUT of the sink at zero. After
    # placing all cap arcs its desired state is the shifted complement of F.
    mask=0
    for v,t in slots:
        if v>=first_frozen:mask |= 1<<(2*(v-first_frozen)+(t=='in'))
    even_flux=sum((1 if t=='out' else -1) for v,t in demand if v%2==0)
    out_count=sum(t=='out' for v,t in demand)
    return dict(C=C,source_phase=C%8,sink=sink,first_frozen=first_frozen,last_unfilled=last_unfilled,
        mask=mask,mask_hex=hex(mask),required_out=sorted(v for v,t in demand if t=='out'),
        required_in=sorted(v for v,t in demand if t=='in'),arc_count=out_count,even_flux=even_flux,
        normalized_slots=sorted([(v-first_frozen,t) for v,t in slots if v>=first_frozen]))

if __name__=='__main__':
    bysum=defaultdict(Fraction)
    for a,b in PACKET:bysum[a+b]+=Fraction(1,a-b)
    assert set(bysum)=={10,14} and not any(bysum.values())
    assert {a%8 for a,b in PACKET}=={b%8 for a,b in PACKET}==set(range(8))
    vals=[cap(c) for c in range(24,32)]
    assert len({v['mask']for v in vals})==1
    print(json.dumps(vals,indent=2))
