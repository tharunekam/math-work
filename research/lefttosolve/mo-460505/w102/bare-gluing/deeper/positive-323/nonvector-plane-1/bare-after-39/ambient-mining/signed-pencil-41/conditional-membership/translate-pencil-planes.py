"""Find contradictory translates after a single signed orbit propagates across bare incidence classes."""
import collections
import importlib.util
import itertools
from pathlib import Path
N=2187
spec=importlib.util.spec_from_file_location("pencil_context",Path(__file__).with_name("extract-pencil-membership.py"))
context=importlib.util.module_from_spec(spec);spec.loader.exec_module(context)

def check_translates(bare,forced,status,signed,plus,minus,axis):
    rows=[set() for _ in range(3481)]; fresh=collections.defaultdict(set)
    for cell in bare:
        f,x=divmod(cell,N);rows[f].add(x)
    for cell in forced:
        f,x=divmod(cell,N);rows[f].add(x);fresh[f].add(x)
    lookup=collections.defaultdict(list)
    for f,P in enumerate(rows):
        for a,b,c in itertools.combinations(sorted(P),3):
            for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
                d,e=sorted((minus(v,u),minus(w,u)))
                lookup[d*N+e].append((f,u))
    touched=set()
    for f in sorted(fresh):
        A=rows[f]
        for a in sorted(fresh[f]):
            for b,c in itertools.combinations(sorted(A-{a}),2):
                d,e=sorted((minus(b,a),minus(c,a)))
                for g,origin in lookup[d*N+e]:
                    shift=minus(a,origin)
                    if f==g and shift==0:continue
                    key=(f,g,shift)
                    if key in touched:continue
                    touched.add(key)
                    B={plus(x,shift) for x in rows[g]}; shared=sorted(A&B)
                    if len(shared)<3:raise AssertionError("triangle index")
                    reason=None
                    if len(shared)>=4:
                        points=shared[:4];reason="four-shared"
                    else:
                        for x,y in itertools.combinations(shared,2):
                            q=next(z for z in shared if z not in {x,y})
                            d=axis(x,y);s=signed.get(d)
                            if s is not None and s!=plus(x,plus(y,q)):
                                points=[x,y,q];reason="noncollinear";break
                    if not reason:continue
                    claims={(f*N+x,1) for x in points}|{(g*N+minus(x,shift),1) for x in points}
                    end=None
                    for x in sorted(A-B):
                        if status(g*N+minus(x,shift))&2:
                            end=["outside-right",x]
                            claims.update({(f*N+x,1),(g*N+minus(x,shift),2)});break
                    if end is None:
                        for x in sorted(B-A):
                            if status(f*N+x)&2:
                                end=["outside-left",x]
                                claims.update({(g*N+minus(x,shift),1),(f*N+x,2)});break
                    if end is None and len(A|B)>=28:
                        xs=sorted(A|B)[:28];end=["capacity",xs]
                        for x in xs:claims.add((f*N+x,1) if x in A else (g*N+minus(x,shift),1))
                    if end:
                        return {"left":f,"right":g,"translation":shift,"shared":points,
                                "equality_reason":reason,"contradiction":end},sorted(claims)
    return None

if __name__=="__main__":
    context.main(check_translates)
