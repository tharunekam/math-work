"""Search for a neutral physical upper cap with arbitrary five-path routing."""
import argparse
from collections import defaultdict
import json
from math import isfinite,lcm
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from cpsat_search import (ARCHIVE_DIR, MAP_FILE, ORTOOLS_VERSION, ROOT, digest, load_engine,
                          require, validated_maps, write_json)
from allowed_arc_search import EXITS,SOURCES,chains
from arc_search import encoded,fronts,moduli,motif_edges,partial_fractions,propagate
from cap_replay_review import degree_check

IN5=(0,2,3,4,5)
OUT5=(0,1,3,4,5)


def free_chains(C,shift,sink,core):
    require(type(C) is int and C>=26 and C%2==shift%2==sink%2,"invalid width/offset parity")
    available,front=fronts(C)
    motif=motif_edges(shift,core)
    require(all(a%2==b%2 for a,b in motif if isinstance(a,int) and isinstance(b,int)),
            "fixed corrections cross parity")
    require(not partial_fractions(encoded(motif)),"nonneutral fixed core")
    mo={a for a,b in motif if isinstance(a,int)}
    mi={b for a,b in motif if isinstance(b,int)}
    require(mo<=available[0] and mi<=available[1] and sink in available[0]-mo,
            "fixed core or sink uses an occupied high slot")
    outs,ins=available[0]-mo-{sink},available[1]-mi
    require(len(outs)==len(ins),"different residual directed degree totals")
    # This splice identifies two half-edges of the one physical low vertex 4.
    # It is not a charged edge and must never be emitted to the physical cap.
    graph=front|dict(motif)|{sink:EXITS[0],EXITS[2]:SOURCES[1]}
    require(len(graph)==len(front)+len(motif)+2,"fixed outgoing slot collision")
    comp,heads,tails=chains(graph,outs|ins)
    starts=[comp[SOURCES[i]] for i in IN5]
    ends=[comp[EXITS[j]] for j in OUT5]
    require(len(set(starts))==len(set(ends))==5,"terminal components overlap on a shore")
    require(all(heads[c]==SOURCES[i] for i,c in zip(IN5,starts)) and
            all(tails[c]==EXITS[j] for j,c in zip(OUT5,ends)),"a physical terminal is internal")
    require(all(tails[comp[a]]==a for a in outs) and all(heads[comp[b]]==b for b in ins),
            "residual high slot conflicts with the fixed graph")
    return comp,len(heads),starts,ends,outs,ins


def build(C,shift,sink,core,cp):
    comp,nc,starts,ends,outs,ins=free_chains(C,shift,sink,core)
    # Adding a chain tail to its own head closes an isolated physical cycle.
    # All other directed high-to-high arcs are initially allowed.
    initial=[(a,b) for a in sorted(outs) for b in sorted(ins) if a!=b and comp[a]!=comp[b]]
    arcs,rounds=propagate(initial)
    model=cp.CpModel()
    variables=[model.new_bool_var(f"hh_{a}_{b}") for a,b in arcs]
    lookup={e:i for i,e in enumerate(arcs)}
    outgoing,incoming,poles=defaultdict(list),defaultdict(list),defaultdict(list)
    circuit=[]
    for i,(a,b) in enumerate(arcs):
        x=variables[i]
        outgoing[a].append(x)
        incoming[b].append(x)
        poles[a+b].append(i)
        circuit.append((comp[a],comp[b],x))
        if a<b and (b,a) in lookup:
            model.add(x+variables[lookup[b,a]]<=1)
    for a in sorted(outs): model.add(sum(outgoing[a])==1)
    for b in sorted(ins): model.add(sum(incoming[b])==1)
    nmod=0
    for S,indices in sorted(poles.items()):
        L=lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in indices))
        weights={i:L//(arcs[i][1]-arcs[i][0]) for i in indices}
        for md in moduli(weights.values(),L):
            co={i:(w+md//2)%md-md//2 for i,w in weights.items() if w%md}
            if not co: continue
            qlo=-((-sum(v for v in co.values() if v<0))//md)
            qhi=sum(v for v in co.values() if v>0)//md
            q=model.new_int_var(qlo,qhi,f"pole_{S}_{md}")
            expr=cp.LinearExpr.weighted_sum([variables[i] for i in co],list(co.values()))
            model.add(expr==md*q)
            nmod+=1
    virtual={}
    for j,a in enumerate(ends):
        for k,b in enumerate(starts):
            if a!=b:
                x=model.new_bool_var(f"close_{OUT5[j]}_{IN5[k]}")
                virtual[(OUT5[j],IN5[k])]=x
                circuit.append((a,b,x))
    covered={v for a,b,_ in circuit for v in (a,b)}
    missing=set(range(nc))-covered
    if missing:
        # Force isolated chain IDs into the sparse graph without any usable arc.
        off=model.new_bool_var("unavailable")
        model.add(off==0)
        for n in sorted(missing): circuit.append((n,(n+1)%nc,off))
    model.add_circuit(circuit)
    diagnostic=model.validate()
    require(not diagnostic,"invalid five-path circuit: "+diagnostic)
    info=dict(C=C,shift=shift,sink=sink,core_id=core,free_slots=len(outs),
              chain_components=nc,initial_arcs=len(initial),arcs=len(arcs),propagation_rounds=rounds,
              modular_equations=nmod,physical_source_indices=list(IN5),physical_exit_indices=list(OUT5),
              virtual_arcs=len(virtual),missing_incident_nodes=sorted(missing),
              variables=len(model.proto.variables),constraints=len(model.proto.constraints))
    return model,arcs,variables,virtual,info


def check_physical(candidate):
    from replay_allowed import extract_upper
    C,edges,sink=degree_check(candidate)
    u=extract_upper(C,edges,sink)
    require(u[1]!=2,"low4 splice closes an isolated physical cycle")
    # A six-cut path ending at low4 is continued along the path starting there.
    physical=[u[1] if u[i]==2 else u[i] for i in IN5]
    require(sorted(physical)==list(OUT5),"physical upper paths do not biject the five shores")
    return u,physical


def save_incumbent(info,output,edges):
    C,shift,sink,core=(info[k] for k in ("C","shift","sink","core_id"))
    candidate=dict(C=C,shift=shift,sink=sink,core_id=core,edges=encoded(motif_edges(shift,core))+edges)
    raw=output.with_suffix(".candidate.json")
    write_json(raw,candidate)
    info["candidate_sha256"]=digest(raw)
    u,physical=check_physical(candidate)
    upper=output.with_suffix(".upper.json")
    write_json(upper,{**candidate,"U":u,"physical_source_indices":list(IN5),
                      "physical_exit_indices":physical,"exact_upper_verified":True})
    info.update(exact_upper_verified=True,actual_U=u,physical_exit_indices_in_source_order=physical,
                upper_sha256=digest(upper),outcome="PHYSICAL_UPPER_CAP_VERIFIED")
    # Classify the already-persisted physical witness only after exact checking.
    maps=validated_maps(json.loads(MAP_FILE.read_bytes()))
    info["in_archived_30"]=tuple(u) in maps
    info["allowed_maps_sha256"]=digest(MAP_FILE)
    if not info["in_archived_30"]:
        info["outcome"]="PHYSICAL_UPPER_CAP_OUTSIDE_ARCHIVED_30"
        return
    from replay_allowed import replay_allowed
    info["witness_choices_sha256"]=digest(ARCHIVE_DIR/"witness_choices.json")
    full=replay_allowed(C,sink,candidate["edges"])
    require(full["U"]==u and len(full["permutations"])==48 and
            {(r["t"],r["m"]) for r in full["permutations"]}==
            {(t,m) for t in range(22,30) for m in range(2,8)},"incomplete archived cap replay")
    path=output.with_suffix(".replay.json")
    write_json(path,full)
    info.update(cap_full_replay=True,finite_paths=48,replay_sha256=digest(path),
                outcome="PHYSICAL_UPPER_CAP_AND_48_BASES_VERIFIED")


def run(C,shift,sink,seconds,output,core_id=None,workers=4,seed=0,build_only=False):
    t=monotonic()
    output=Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=C,shift=shift,sink=sink,core_id=core_id,workers=workers,seed=seed,
              seconds_requested=seconds,build_only=build_only,solver="CP-SAT unrestricted physical routing",
              ortools_version=ORTOOLS_VERSION,solver_incumbent=False,exact_upper_verified=False,
              cap_full_replay=False,in_archived_30=None,formal_exclusion=False,
              full_problem_solved=False,source_sha256=digest(__file__))
    stage="build"
    try:
        require(isfinite(seconds) and seconds>0 and type(workers) is int and 1<=workers<2**31 and
                type(seed) is int and 0<=seed<2**31,"invalid solver parameters")
        cp,binaries=load_engine()
        files=[ROOT/"cap-search"/name for name in ("cpsat_search.py","allowed_arc_search.py","arc_search.py")]
        files += [ROOT/"triage-upper"/name for name in ("port_filter.py","odd_relations.py")]
        files += [ROOT/"cap_replay_review.py",ARCHIVE_DIR/"replay_allowed.py"]
        if core_id is not None: files.append(ROOT/"triage-upper/eight-corrections.json")
        info.update(dependencies_sha256={str(p.relative_to(ROOT)):digest(p) for p in files},
                    engine_sha256=binaries)
        model,arcs,x,virtual,desc=build(C,shift,sink,core_id,cp)
        with TemporaryDirectory(dir=output.parent) as tmp:
            pb=Path(tmp)/"model.pb"
            require(model.export_to_file(str(pb)),"model export failed")
            info["model_proto_sha256"]=digest(pb)
        info.update(desc,model_validated=True,build_seconds=monotonic()-t)
        write_json(output.with_suffix(".model.json"),info)
        if build_only:
            info["status"]="BUILT"
        else:
            stage="solver"
            solver=cp.CpSolver()
            solver.parameters.num_search_workers=workers
            solver.parameters.random_seed=seed
            solver.parameters.max_time_in_seconds=seconds
            solver.parameters.stop_after_first_solution=True
            status=solver.solve(model)
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time,num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts,solver_response=solver.response_stats(),
                        solver_incumbent=status in (cp.OPTIMAL,cp.FEASIBLE))
            require(status!=cp.MODEL_INVALID,"invalid model: "+solver.solution_info())
            if info["solver_incumbent"]:
                stage="physical_or_archived_replay"
                closure=[(j,k) for (j,k),v in virtual.items() if solver.value(v)]
                require(len(closure)==5 and {j for j,k in closure}==set(OUT5) and
                        {k for j,k in closure}==set(IN5),"virtual closure is not a matching")
                info["selected_virtual_closures"]=closure
                save_incumbent(info,output,[e for e,v in zip(arcs,x) if solver.value(v)])
    except Exception as error:
        info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"]=monotonic()-t
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps(info,sort_keys=True),flush=True)
    return info


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("C","shift","sink"):parser.add_argument(k,type=int)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--build-only",action="store_true")
    result=run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in result else 0)
