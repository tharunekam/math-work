"""Build-only verification of the physical closure families and unchanged direct equations."""
from collections import Counter
from itertools import permutations
import json
from check_hybrid_poles import key
import symmetric_cap_search as sym


def spans(w,v):
    # Explicit bipartite graph, independently of one_cycle's composed indexing.
    graph={i:5+j for i,j in enumerate(w)}|{5+j:k for j,k in enumerate(v)}
    used=set()
    p=0
    while p not in used:
        used.add(p)
        p=graph[p]
    return len(used)==10 and p==0


def check(C,z,archived,cp):
    base,_,_,_,_=sym.direct.build(C,0,z,None,cp)
    new,arcs,x,virtual,info=sym.build(C,0,z,None,cp,archived)
    nc=info["retained_noncircuit_rows"]
    expected=Counter(key(base,ct) for ct in base.proto.constraints if not ct.has_circuit())
    assert expected==Counter(key(new,new.proto.constraints[i]) for i in range(nc))
    _,_,starts,ends,_,_=sym.free_chains(C,0,z,None)
    family=info["closure_family"]
    pure=[w for w in permutations(range(5)) if z!=10 or w[0]==0]
    if archived:
        maps=json.loads(sym.MAP_FILE.read_bytes())
        ph={tuple(sym.OUT5.index(u[1] if u[i]==2 else u[i]) for i in sym.IN5) for u in maps}
    else:ph=set(pure)
    active_w={w for w in pure if (not archived or w.index(1) in (3,4)) and any(spans(w,v) for v in family)}
    assert ph==active_w
    hist=Counter(sum(spans(w,v) for v in family) for w in ph)
    name=lambda i:new.proto.variables[i].name
    choices={f"choice_{k}" for k in range(len(family))}
    selector_eq=new.proto.constraints[nc].linear
    assert set(map(name,selector_eq.vars))==choices and set(selector_eq.coeffs)=={1}
    assert list(selector_eq.domain)==[1,1]
    real=list(zip(arcs,x))
    comp,_,_,_,_,_=sym.free_chains(C,0,z,None)
    circ=next(ct.circuit for ct in new.proto.constraints if ct.has_circuit())
    actual=Counter((a,b,name(lit)) for a,b,lit in zip(circ.tails,circ.heads,circ.literals))
    want=Counter((comp[a],comp[b],v.name) for (a,b),v in real)
    normalized={}
    for (oj,si),vl in virtual.items():
        j,k=sym.OUT5.index(oj),sym.IN5.index(si)
        assert ends[j]!=starts[k]
        want[ends[j],starts[k],vl.name]+=1
        normalized[vl.name]=(j,k)
    assert actual==want
    for k in info["eligible_closures"]:
        v=family[k]
        assignment={s:int(s==f"choice_{k}") for s in choices}
        assignment.update({n:int(v[j]==i) for n,(j,i) in normalized.items()})
        rows=0
        for ct in new.proto.constraints:
            if not ct.has_linear() or list(ct.enforcement_literal):continue
            ids=list(map(name,ct.linear.vars))
            if not ids or not all(i in assignment for i in ids):continue
            total=sum(w*assignment[i] for w,i in zip(ct.linear.coeffs,ids))
            a,b=ct.linear.domain
            assert a<=total<=b
            rows+=1
        assert rows>=1+len(virtual)
    if archived:
        assert sum(bool(list(c.enforcement_literal)) for c in new.proto.constraints)==len(arcs)
    return {"C":C,"sink":z,"mode":info["closure_mode"],"family_size":len(family),
            "admitted_wirings":len(ph),"closure_multiplicity":dict(sorted(hist.items())),
            "unchanged_parent_rows":nc,"virtual_pairs":len(virtual),
            "variables":info["variables"],"constraints":info["constraints"]}


def main():
    cp,_=sym.load_engine()
    rows=[check(90,10,False,cp),check(70,0,False,cp),check(90,10,True,cp)]
    print(json.dumps({"status":"pass","checks":rows,"physical_cap_solves":0},sort_keys=True))


if __name__=="__main__":main()
