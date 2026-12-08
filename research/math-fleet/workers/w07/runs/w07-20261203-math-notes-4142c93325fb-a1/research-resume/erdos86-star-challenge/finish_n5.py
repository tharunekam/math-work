"""Split the all-outgoing final Q5 orbit by top-edge pattern in one neighboring square."""
from itertools import product
from pathlib import Path
import sys
import re
from search_star_smt import formula,z3_context
from screen_glues import star_outcomes


def patterns():
    edges=[(d,v) for d in (0,1) for v in range(4) if not(v>>d)&1]
    todo=set(range(15)) # four edges would give a complete square
    while todo:
        m=min(todo);orb=set()
        for tr,sw in product(range(4),range(2)):
            q=0
            for l,(d,v) in enumerate(edges):
                if not(m>>l)&1:continue
                df=d^sw;v=(((v>>1)|((v&1)<<1)) if sw else v)^tr
                q|=1<<edges.index((df,v&~(1<<df)))
            orb.add(q)
        assert orb<=todo;todo-=orb
        yield m,len(orb),edges


if __name__=='__main__':
    lo,hi,seconds=map(int,sys.argv[1:4]); pats=list(patterns());assert sum(m for _,m,_ in pats)==15
    for l,(mask,size,edges) in enumerate(pats):
        if not lo<=l<hi:continue
        fixes=[(i,v,True) for v in range(4) for i in (2,3,4)] + [(d,v|4,bool(mask>>j&1)) for j,(d,v) in enumerate(edges)]
        s,names=formula(5,0,1000*seconds,fixed=fixes,no_opposites=False)
        # Choose an outside coordinate whose parallel copy of the specified empty square
        # has the fewest present edges. The external S3 symmetry guarantees one.
        extra=[]
        for j in (3,4):
            mins=mask.bit_count(); top=[f'e{v|(1<<j)}_{d}' for d,v in edges]
            if mins:extra.append(f'(assert ((_ at-least {mins}) '+ ' '.join(top)+'))')
        q=z3_context();status=q(s+'\n'+'\n'.join(extra)+'\n(check-sat)');print(l,mask,size,status,flush=True)
        if status=='sat':
            vals=q('(get-value ('+' '.join(names)+'))');graph=[0]*5
            for v,d,b in re.findall(r'\(e(\d+)_(\d+) (true|false)\)',vals):
                v=int(v);d=int(d)
                if b=='true':graph[d]|=1<<((v&((1<<d)-1))|((v>>(d+1))<<d))
            outcomes=list(star_outcomes(graph));assert outcomes[0][1]>0 and all(x[2:4]==(0,0) for x in outcomes)
            print('candidate E D',*outcomes[0][:2],'masks',*[hex(x) for x in graph],flush=True)
