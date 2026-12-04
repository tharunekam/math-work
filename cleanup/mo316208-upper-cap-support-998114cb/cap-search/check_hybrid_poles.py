"""Direct coefficient, untouched-constraint, fallback, and uniform small-width controls."""
from collections import Counter,defaultdict
import json
from math import gcd,lcm
from unittest.mock import patch
import hybrid_any_search as hybrid


def universal(parity):
    ds=set(range(1 if parity else 2,100,2))
    layers=[]
    while True:
        L=lcm(*ds)
        gone={d:L//lcm(*(ds-{d})) for d in ds if L!=lcm(*(ds-{d}))}
        if not gone:break
        ds-=gone.keys()
        layers.append(gone)
    return {"lengths":sorted(ds),"elimination_rounds":layers,"L":lcm(*ds),
            "absolute_activity_bound":2*sum(lcm(*ds)//d for d in ds)}


def key(model,ct):
    p=model.proto
    name=lambda i:p.variables[i].name
    if ct.has_linear():
        eq=ct.linear
        ws=sorted((name(i),v) for i,v in zip(eq.vars,eq.coeffs))
        bounds=tuple(eq.domain)
        return ("linear",tuple(ws),bounds)
    if ct.has_circuit():
        c=ct.circuit
        return ("circuit",tuple(sorted((a,b,name(v)) for a,b,v in zip(c.tails,c.heads,c.literals))))
    if ct.has_bool_or():return ("or",tuple(ct.bool_or.literals))
    if ct.has_bool_and():return ("and",tuple(ct.bool_and.literals))
    raise AssertionError("unexpected constraint")


def compare(C,cp,force=False):
    original,_,_,_,_=hybrid.frozen.build(C,0,10,None,cp)
    if force:
        # Exercise the exact fallback using a legal small model without solving it.
        with patch.object(hybrid,"direct_safe",return_value=False):
            model,arcs,_,_,info=hybrid.build(C,0,10,None,cp)
    else:model,arcs,_,_,info=hybrid.build(C,0,10,None,cp)
    selected={s for s,r in info["direct_row_stats"].items() if r["direct"]}
    kept=Counter()
    for eq in original.proto.constraints:
        if eq.has_linear():
            qnames=[original.proto.variables[i].name for i in eq.linear.vars]
            if any(w.startswith("pole_") and int(w.split("_")[1]) in selected for w in qnames):
                continue
        kept[key(original,eq)]+=1
    prefix=len(model.proto.constraints)-len(selected)
    assert kept==Counter(key(model,model.proto.constraints[i]) for i in range(prefix))
    denominator=defaultdict(list)
    for a,b in arcs:denominator[a+b].append((a,b))
    for r,s in enumerate(sorted(selected),prefix):
        eq=model.proto.constraints[r].linear
        assert list(eq.domain)==[0,0]
        coeff=dict(zip((model.proto.variables[i].name for i in eq.vars),eq.coeffs))
        assert set(coeff)=={f"hh_{a}_{b}" for a,b in denominator[s]}
        # Equal nonzero coefficient times signed d for every term means exact
        # partial fractions up to a shared scale and sign, independent of LCM.
        scales={coeff[f"hh_{a}_{b}"]*(b-a) for a,b in denominator[s]}
        assert len(scales)==1 and next(iter(scales))!=0
        assert gcd(*coeff.values())==1
    return dict(C=C,forced_crt_fallback=force,physical_cap_solves=0,
                direct_poles=len(selected),retained_source_rows=prefix,
                remaining_modular_rows=info["modular_equations"],variables=info["variables"],
                constraints=info["constraints"])


def main():
    cp,_=hybrid.load_engine()
    bounds={k:universal(k) for k in (0,1)}
    assert bounds[0]["absolute_activity_bound"]==44845089660
    assert bounds[1]["absolute_activity_bound"]==7914709409754
    assert hybrid.direct_safe([2**54+1,-(2**54+3),1],cp)
    assert not hybrid.direct_safe([2**63,-1],cp)
    assert not hybrid.direct_safe([2**62-1,1,-(2**62-2)],cp)
    # The first value cannot round-trip through binary64. Verify the proto
    # exactly retains it when direct integer coefficients are constructed.
    model=cp.CpModel()
    coefficient=2**54+1
    x,y=model.new_bool_var("x"),model.new_bool_var("y")
    model.add(cp.LinearExpr.weighted_sum([x,y],[coefficient,-1])==0)
    assert not model.validate()
    assert coefficient in map(abs,model.proto.constraints[0].linear.coeffs)
    print(json.dumps({"status":"pass","universal_C26_to_C90":bounds,
                      "model_checks":[compare(C,cp) for C in (90,150)]+[compare(90,cp,True)],
                      "int64_refusal_controls":2,"above_binary64_exact":True,
                      "physical_cap_solves":0},sort_keys=True))


if __name__=="__main__":main()
