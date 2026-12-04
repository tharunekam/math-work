"""Branch-free degree exclusion for the specified C90 upper core and odd quartet."""
from collections import Counter
from fractions import Fraction
import json

Q=((10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12))
CORE=((-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16))
QUARTET=((22,25),(26,21),(28,19),(46,1))
SHAPES={"T":(2,-3,-6),"G":(1,-2,-3,-6),"H":(-6,7,14,-21),"K":(3,-4,-12)}
WIDTH,SINK=90,10


def base_slots(q=QUARTET):
    c=WIDTH
    slots=[{u for e in Q for u in range(c-8-e[k],-1,-8)} for k in (0,1)]
    # Derive the same holes again as an independent complement of the bulk.
    occupied=[{c+8*j-e[k] for e in Q for j in range(40)} for k in (0,1)]
    assert slots==[set(range(c+10))-s for s in occupied]
    for k in (0,1):
        used=[e[k] for e in (*CORE,*q) if e[k]>=0]
        if k==0:used.append(SINK)
        assert len(used)==len(set(used)) and set(used)<=slots[k]
        slots[k]-=set(used)
    return {(k,u) for k,s in enumerate(slots) for u in s}


def tile(tag,p,k):
    es=tuple(sorted((p-k*d,p+k*d) for d in SHAPES[tag]))
    return es,frozenset((role,e[role]) for e in es for role in (0,1))


def catalog(names,slots):
    roof=max(u for side,u in slots)
    rows={}
    for tag in names:
        shape=SHAPES[tag]
        assert sum(Fraction(1,d) for d in shape)==0
        radius=max(map(abs,shape))
        for k in range(-(roof//(2*radius)),roof//(2*radius)+1):
            if not k:continue
            for p in range(abs(k)*radius,roof-abs(k)*radius+1):
                es,fields=tile(tag,p,k)
                if fields<=slots:rows[tag,p,k]=(es,fields)
    return rows


def independently_incident(names,slots,field):
    side,u=field
    found=set()
    for tag in names:
        radius=max(map(abs,SHAPES[tag]))
        for k in range(-99//(2*radius)-1,99//(2*radius)+1):
            if not k:continue
            for d in SHAPES[tag]:
                p=u+(1-2*side)*k*d
                es,fields=tile(tag,p,k)
                if field in fields and fields<=slots:found.add((tag,p,k))
    return found


def name(field):return ("out" if field[0]==0 else "in")+str(field[1])


def force(names):
    slots=base_slots()
    rows=catalog(names,slots)
    raw={f:{r for r,(_,s) in rows.items() if f in s} for f in slots}
    available=set(rows);used=set();trace=[]
    while slots-used:
        f=min(sorted(slots-used),key=lambda v:len(raw[v]&available))
        options=sorted(raw[f]&available)
        assert raw[f]==independently_incident(names,slots,f)
        step={"required_slot":name(f),"initial_options":[
            {"tile":r,"conflicts":[name(v) for v in sorted(rows[r][1]&used)]}
            for r in sorted(raw[f])],"remaining_options":options}
        trace.append(step)
        if not options:break
        if len(options)>1:break
        r=options[0];es,s=rows[r];step["forced_edges"]=es;used.update(s)
        available={r for r in available if not rows[r][1]&s}
    return {"shapes":names,"slots_per_direction":len(slots)//2,"row_count":len(rows),
            "rows_per_shape":dict(sorted(Counter(x[0] for x in rows).items())),
            "trace":trace,"contradiction":not trace[-1]["remaining_options"]}


if __name__=="__main__":
    outcomes=[force("TG"),force("TGH")]
    assert all(r["contradiction"] for r in outcomes)
    print(json.dumps({"status":"exact degree-only contradiction","C":WIDTH,"shift":0,"sink":SINK,
                      "odd_quartet":QUARTET,"results":outcomes,
                      "solver_calls":0},sort_keys=True,indent=2))
