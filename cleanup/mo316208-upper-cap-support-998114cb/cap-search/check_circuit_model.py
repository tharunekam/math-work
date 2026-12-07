"""Audit emitted circuit records and solve a six-path toy, with/without detached cycle."""
from collections import Counter
import json
from circuit_search import (EXITS, MAP_FILE, SOURCES, build, chain_ids, circuit_model,
                            exact_int, load_engine, np, restore_ranks, validated_maps)
from cpsat_search import row_limits


def small(cp,mode):
    # Two possible maps have some identical virtual endpoint pairs. Distinct
    # selector literals guard parallel virtual edges as in the full model.
    maps=[(0,1,2,3,4,5),(1,0,2,3,4,5)]
    u=maps[1]
    model=cp.CpModel()
    y=[model.new_bool_var("y0"),model.new_bool_var("y1")]
    model.add(sum(y)==1)
    model.add(y[1 if mode!="wrong_map" else 0]==1)
    colors=[model.new_int_var(0,5,f"k{i}") for i in range(14)]
    for i in range(6):
        model.add(colors[i]==i)
        model.add(colors[6+i]==sum(x.index(i)*v for x,v in zip(maps,y)))
    real=[(i,6+u[i]) for i in range(1,6)]
    if mode=="detached":
        real.extend([(0,6+u[0]),(12,13),(13,12)])
    else:
        real.extend([(0,12),(12,13),(13,6+u[0])])
    on=model.new_bool_var("real")
    model.add(on==1)
    for a,b in real:model.add(colors[a]==colors[b])
    circ=[(a,b,on) for a,b in real]
    for j in range(6):
        for m,v in zip(maps,y):
            circ.append((6+j,(m.index(j)+1)%6,v))
    model.add_circuit(circ)
    assert not model.validate()
    solver=cp.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=1
    solver.parameters.max_time_in_seconds=2
    status=solver.solve(model)
    assert status==(cp.OPTIMAL if mode=="joined" else cp.INFEASIBLE)
    values=[1]*len(real)+[-1]*14
    if mode=="joined":
        restore_ranks(values,real,14,len(real))
        assert all(values[len(real)+a]+1==values[len(real)+b] for a,b in real)
    elif mode=="detached":
        try: restore_ranks(values,real,14,len(real))
        except ValueError as error: assert "cycle" in str(error)
        else: raise AssertionError("cycle received real-chain ranks")
    return solver.status_name(status)


def main():
    cp,_=load_engine()
    maps=validated_maps(json.loads(MAP_FILE.read_bytes()))
    results=[]
    for C,shift,sink,core in ((70,0,0,None),(90,4,0,0)):
        problem,arcs,selectors,info=build(C,shift,sink,maps,core)
        model,_,_,rank0,d=circuit_model(problem,arcs,selectors,maps,info,cp)
        comp=chain_ids(info)
        proto=model.proto
        assert not d["missing_incident_nodes"]
        cons=problem["constraints"]
        mat=cons.A.tocsr()
        q=0
        for r in range(mat.shape[0]):
            lo,hi=mat.indptr[r:r+2]
            indices=mat.indices[lo:hi]
            if any(rank0<=k<rank0+d["circuit_nodes"] for k in indices):continue
            row=proto.constraints[q]
            q+=1
            assert row.has_linear()
            assert row_limits(cons.lb[r],cons.ub[r],cp)==tuple(row.linear.domain)
            assert dict(zip(row.linear.vars,row.linear.coeffs))==dict(zip(indices,mat.data[lo:hi]))
        assert q==len(proto.constraints)-1==mat.shape[0]-len(arcs)
        rec=proto.constraints[q]
        assert rec.has_circuit()
        found=Counter(zip(rec.circuit.tails,rec.circuit.heads,rec.circuit.literals))
        expected=Counter((comp[a],comp[b],e) for e,(a,b) in enumerate(arcs))
        for k in info["eligible_maps"]:
            for i,j in enumerate(maps[k]):
                expected[(comp[EXITS[j]],comp[SOURCES[(i+1)%6]],selectors[k])]+=1
        assert expected==found
        assert all(a!=b for a,b,_ in found)
        assert {v for a,b,_ in found for v in (a,b)}==set(range(info["chain_components"]))
        results.append(dict(C=C,shift=shift,sink=sink,core_id=core,**d))
    smoke={case:small(cp,case) for case in ("joined","detached","wrong_map")}
    print(json.dumps(dict(status="pass",models=results,toy=smoke,physical_cap_solves=0),sort_keys=True))


if __name__=="__main__":main()
