"""Split the full Q5 positive-defect/star-optimal existence question by the 16 empty-face orbits."""
from itertools import permutations, product
import sys
import re
from screen_glues import star_outcomes
from search_star_smt import formula, z3_context


def corner_orbits():
    # In an empty square, selecting the two directions of the square is always a legal replacement
    # for the corner star. Hence a star optimum has at least two of its three outgoing edges at each corner.
    todo=set(product([3,5,6,7],repeat=4))
    while todo:
        a=min(todo);orbit=set()
        for p,tr,swap in product(permutations(range(3)), range(4),range(2)):
            b=[0]*4
            for corner,mask in enumerate(a):
                w=(((corner>>1)|((corner&1)<<1)) if swap else corner)^tr
                b[w]=sum(1<<p[i] for i in range(3) if mask>>i&1)
            orbit.add(tuple(b))
        assert orbit<=todo
        todo-=orbit
        yield a,len(orbit)


if __name__=='__main__':
    lo,hi,seconds=map(int,sys.argv[1:4])
    orbits=list(corner_orbits());assert len(orbits)==16 and sum(o[1] for o in orbits)==256
    for k, (corners,size) in enumerate(orbits):
        if not lo<=k<hi:continue
        fix=[(2+i,v,bool(mask>>i&1)) for v,mask in enumerate(corners) for i in range(3)]
        s,names=formula(5,0,1000*seconds,fixed=fix,no_opposites=False);query=z3_context();status=query(s+'\n(check-sat)');print(k,corners,size,status,flush=True)
        if status=='sat':
            vals=query('(get-value ('+' '.join(names)+'))'); graph=[0]*5
            for v,d,b in re.findall(r'\(e(\d+)_(\d+) (true|false)\)',vals):
                v=int(v);d=int(d)
                if b=='true':graph[d]|=1<<((v&((1<<d)-1))|((v>>(d+1))<<d))
            outcomes=list(star_outcomes(graph));assert outcomes[0][1]>0 and all(x[2]==0 and x[3]==0 for x in outcomes)
            print('candidate E D',*outcomes[0][:2],'masks',*[hex(x) for x in graph],flush=True)
