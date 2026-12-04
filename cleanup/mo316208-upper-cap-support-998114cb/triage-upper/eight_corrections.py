from fractions import Fraction
from collections import defaultdict
from port_filter import fixed,fronts,valid
import json
BASE={2:(-2,),8:(1,),10:(-2,-3,-6),12:(1,),18:(-2,)}
def make(ks,p):
    core=BASE|{p:ks}
    return [(a-k,a+k) for a,vals in core.items() for k in vals]
def case(ks,p):
    hh=make(ks,p);dom=[v for e in hh for v in e]
    dst={('s',2):('e',0),('s',4):('e',1),('s',10):('e',10),('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}
    surviving=[]
    for C in range(26,92):
        sl,front=fronts(C)
        for s in range(max(0,-min(dom)),C+9-max(dom)+1):
            if s%2!=C%2:continue
            es=[e for e in fixed(s) if any(not isinstance(a,int) for a in e)]+[(a+s,b+s) for a,b in hh]
            if not all((not isinstance(a,int) or a in sl[0]) and (not isinstance(b,int) or b in sl[1]) for a,b in es):continue
            g=front|dict(es)
            if not valid(g,dst):continue
            for z in sorted(sl[0]-set(dict(es))):
                if z%2==C%2 and valid(g|{z:('e',0)},dst):surviving.append((C,s,z));break
    for s in (100,110):
        es=[e for e in fixed(s) if any(not isinstance(a,int) for a in e)]+[(a+s,b+s) for a,b in hh]
        assert len(set(a for a,b in es))==len(es)==len(set(b for a,b in es))
        for n in (s+72,s+120):
            def act(v):return n-v if isinstance(v,int) else v[1]
            assert sum(Fraction(1,act(a)**2-act(b)**2) for a,b in es)==0
    return dict(midpoint=p,replacement_halfspans=ks,hh=hh,range=[min(dom),max(dom)],first_partial=surviving[0] if surviving else None,admissible_C_shifts=len(surviving))
if __name__=='__main__':
    choices=[((-3,-6),2),((-3,-6),18)]+[((-2,-3,*tail),10) for tail in [(-7,-42),(-8,-24),(-9,-18),(-5,30)]]
    print(json.dumps([case(*v) for v in choices]))
