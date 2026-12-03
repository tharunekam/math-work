"""Twelve D4 corner cases at total eleven; ordinary 35 x 35 geometry."""
from itertools import product
import sys
from prior_model import model_run,rectangle,cells

P=(((2,3),(3,0)),((0,3),(3,2)),((0,0),(0,2)),((0,0),(2,0)))
T=(1,0,3,2)
S=35
QUADS=(rectangle(0,17,0,17),rectangle(0,17,18,35),
       rectangle(18,35,0,17),rectangle(18,35,18,35))
CROSS=rectangle(0,35,17,18)|rectangle(17,18,0,35)
ALL=[('A'+str(i),(2,3,3,3),i,None) for i in (0,2)]
ALL += [('B'+str(i)+str(j),(2,3,4,2),i,j)
        for i,j in product(range(4),repeat=2) if (i,j)<=(T[j],T[i])]

def fixed(i,j):
    empty=set(P[i])
    occupied=QUADS[0]-empty
    if j is not None:
        more={(34-r,34-c) for r,c in P[j]}
        empty|=more
        occupied|=QUADS[3]-more
    return empty,occupied

def run(name,caps,i,j,mode,solver,limit,cert=False):
    empty,occupied=fixed(i,j)
    groups=list(QUADS);costs=list(caps)
    if mode=='cross4':
        groups.append(CROSS);costs.append(4)
    if mode=='bound':
        # An external 9 x 9 corner of each quarter costs at least 2.
        for index,cap in enumerate(caps):
            if cap<=2:
                continue
            top=0 if index<2 else 26;left=0 if index%2==0 else 26
            first=rectangle(top,top+9,left,left+9)
            groups.append(QUADS[index]-first);costs.append(cap-2)
    result=model_run(name+'-'+mode,groups,costs,solver,cert=cert,limit=limit,
                     fixed_empty=sorted(empty),fixed_occupied=sorted(occupied))
    if result.get('status')=='SAT':
        used=set().union(*(cells(t) for t in result['tiles']))
        print('PHYSICAL',name,1225-len(used),len(result['tiles']),len(CROSS-used),flush=True)
    return result

if __name__=='__main__':
    solver=sys.argv[1];mode=sys.argv[2];limit=int(sys.argv[3])
    wanted=set(sys.argv[4:])
    assert len(ALL)==12
    for case in ALL:
        if not wanted or case[0] in wanted:
            run(*case,mode,solver,limit)
