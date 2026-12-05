"""Minimum number of field-linear TD rows consumed by a new mixed six-block."""
from itertools import combinations
from collections import Counter
import json,sys
from represent import plane

def analyze(q):
    pts,linebits,frame=plane(q)
    points=range(len(pts))
    def unpack(bits):
        while bits:
            b=bits&-bits;bits^=b;yield b.bit_length()-1
    incidence={bits:tuple(unpack(bits)) for a in points for bits in linebits[a] if bits}
    # Every six-point set with a frame has one image of this form. A set
    # spanning the plane with no frame has five collinear points and one outsider.
    fset=set(frame);other=[p for p in points if p not in fset]
    examples={};classes=Counter();minimum=len(pts)
    def inspect(six,case):
        nonlocal minimum
        secants={linebits[i][j] for i,j in combinations(six,2)}
        centers=Counter(p for k in secants for p in incidence[k])
        mincount=min(len(secants)-v for p,v in centers.items() if p not in six)
        classes[case,mincount]+=1
        if mincount<minimum:
            minimum=mincount
            center=next(p for p,v in centers.items() if p not in six and len(secants)-v==mincount)
            examples[minimum]={'six':list(six),'center':center,'coordinates':[pts[p] for p in six],'center_coordinates':pts[center]}
    for a,b in combinations(other,2):inspect((*frame,a,b),'frame')
    # The secant structure of a five-point line and one outsider depends
    # only on incidence, so one exemplar suffices for that case.
    line=next(iter(incidence));five=incidence[line][:5];outsider=next(p for p in points if not line>>p&1)
    inspect((*five,outsider),'five_on_one_line')
    return {'q':q,'least_original_transversals_consumed_by_a_noncollinear_six_block':minimum,'normalized_configuration_counts':{str(k):v for k,v in classes.items()},'equality_witness':examples[minimum]}
if __name__=='__main__':print(json.dumps(analyze(int(sys.argv[1])),indent=2))
