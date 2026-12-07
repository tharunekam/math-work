"""Shrink virtual closure symmetry in the exact direct-pole physical-cap model."""
import argparse
from collections import defaultdict
from itertools import permutations
import json
from math import isfinite
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import hybrid_any_search as direct
from any_circuit_search import (IN5,OUT5,MAP_FILE,ORTOOLS_VERSION,ROOT,digest,free_chains,
                                load_engine,require,save_incumbent,validated_maps,write_json)

DIRECT_SHA="fd1667fe84190e5d1f9f3923728e869d2ea58a94cc0cefde41d9b78d1b2e1a43"
FAMILY=ROOT/"triage-upper/physical-reductions.json"
FAMILY_SHA="2512125669d29285f36174b1537253290a6dd3817fed892be54c3d7488fcf012"
CHECK=ROOT/"triage-upper/check-physical-reductions.json"
CHECK_SHA="bdec5d0ee855497db6f2775994b3bd7651844058280b80cf4c4ebfcc3878dbac"
ARCHIVED_TWO=((1,0,2,4,3),(1,0,3,2,4))


def one_cycle(w,v):
    seen=set()
    i=0
    while i not in seen:
        seen.add(i)
        i=v[w[i]]
    return i==0 and len(seen)==5


def project(u):
    require(u[1]!=2,"archived map glues a low4 cycle")
    return tuple(OUT5.index(u[1] if u[i]==2 else u[i]) for i in IN5)


def closures(shift,sink,archived_only):
    require(digest(FAMILY)==FAMILY_SHA and digest(CHECK)==CHECK_SHA,"closure certificate pin changed")
    mode="direct" if sink==shift+10 else "general"
    require(not archived_only or mode=="direct","archived-only alternative requires direct low2-to-sink")
    all_w=[w for w in permutations(range(5)) if mode=="general" or w[0]==0]
    if archived_only:
        family=list(ARCHIVED_TWO)
        maps=validated_maps(json.loads(MAP_FILE.read_bytes()))
        target={project(u) for u in maps}
        admitted={w for w in all_w if w.index(1) in (3,4) and any(one_cycle(w,v) for v in family)}
        require(len(target)==6 and admitted==target,"two-closure archived routing check failed")
        # Every physical W has exactly five possible lifts to the cut low4.
        require(all(sum(project(u)==w for u in maps)==5 for w in target),"incomplete archived lifts")
        return "archived_direct",family
    data=json.loads(FAMILY.read_bytes())["closure_family_review"][mode]
    family=[tuple(v) for v in data["family"]]
    wanted=6 if mode=="direct" else 12
    require(len(set(family))==len(family)==wanted and all(sorted(v)==list(range(5)) for v in family),
            "invalid fixed closure permutations")
    require(all(any(one_cycle(w,v) for v in family) for w in all_w),"uncovered physical wiring")
    return mode,family


def build(C,shift,sink,core,cp,archived_only=False):
    require(digest(direct.__file__)==DIRECT_SHA,"direct-pole parent pin changed")
    mode,family=closures(shift,sink,archived_only)
    old,arcs,old_x,old_virtual,info=direct.build(C,shift,sink,core,cp)
    comp,nc,starts,ends,_,_=free_chains(C,shift,sink,core)
    if mode!="general":require(starts[0]==ends[0],"low2 does not terminate directly at sink")
    discarded={v.index for v in old_virtual.values()}
    model=cp.CpModel()
    remap={}
    for i,v in enumerate(old.proto.variables):
        if i not in discarded:
            lo,hi=v.domain
            remap[i]=model.new_int_var(lo,hi,v.name)
    circuit=[]
    seen_circuit=False
    for ct in old.proto.constraints:
        require(not list(ct.enforcement_literal),"unexpected reified parent row")
        if ct.has_circuit():
            require(not seen_circuit,"multiple parent circuits")
            seen_circuit=True
            cs=ct.circuit
            for a,b,v in zip(cs.tails,cs.heads,cs.literals):
                if v not in discarded:circuit.append((a,b,remap[v]))
        elif ct.has_linear():
            eq=ct.linear
            lo,hi=eq.domain
            model.add_linear_constraint(cp.LinearExpr.weighted_sum([remap[v] for v in eq.vars],
                                                                    list(eq.coeffs)),lo,hi)
        elif ct.has_bool_or() or ct.has_bool_and():
            xs=ct.bool_or.literals if ct.has_bool_or() else ct.bool_and.literals
            args=[remap[v] if v>=0 else ~remap[-v-1] for v in xs]
            if ct.has_bool_or():model.add_bool_or(args)
            else:model.add_bool_and(args)
        else:raise ValueError("unexpected parent constraint")
    require(seen_circuit,"physical circuit is absent")
    retained_rows=len(model.proto.constraints)
    require(retained_rows==len(old.proto.constraints)-1,"non-circuit row omitted")
    selectors=[model.new_bool_var(f"choice_{i}") for i in range(len(family))]
    model.add(sum(selectors)==1)
    grouped=defaultdict(list)
    eligible=[]
    for i,v in enumerate(family):
        pairs=[(OUT5[j],IN5[k]) for j,k in enumerate(v)]
        if any(pair not in old_virtual for pair in pairs):
            model.add(selectors[i]==0)
            continue
        eligible.append(i)
        for pair in pairs:grouped[pair].append(selectors[i])
    virtual={}
    for (oj,si),options in sorted(grouped.items()):
        y=model.new_bool_var(f"close_{oj}_{si}")
        model.add(y==sum(options))
        virtual[oj,si]=y
        circuit.append((ends[OUT5.index(oj)],starts[IN5.index(si)],y))
    present={v for a,b,_ in circuit for v in (a,b)}
    missing=set(range(nc))-present
    if missing:
        absent=model.new_bool_var("absent_family_edge")
        model.add(absent==0)
        for n in sorted(missing):circuit.append((n,(n+1)%nc,absent))
    model.add_circuit(circuit)
    x=[remap[v.index] for v in old_x]
    if archived_only:
        color=[model.new_bool_var(f"up2_{i}") for i in range(nc)]
        for i,c in enumerate(starts):model.add(color[c]==int(i in (3,4)))
        model.add(color[ends[1]]==1)
        for i,(a,b) in enumerate(arcs):model.add(color[comp[a]]==color[comp[b]]).only_enforce_if(x[i])
    diagnostic=model.validate()
    require(not diagnostic,"invalid symmetric closure model: "+diagnostic)
    info.update(parent_direct_variables=info["variables"],parent_direct_constraints=info["constraints"],
                parent_virtual_arcs=info["virtual_arcs"],retained_noncircuit_rows=retained_rows,
                closure_mode=mode,closure_family=[list(v) for v in family],eligible_closures=eligible,
                closure_selectors=len(selectors),virtual_arcs=len(virtual),missing_family_nodes=sorted(missing),
                variables=len(model.proto.variables),constraints=len(model.proto.constraints))
    return model,arcs,x,virtual,info


def run(C,shift,sink,seconds,output,core_id=None,workers=4,seed=0,build_only=False,archived_only=False):
    t=monotonic()
    output=Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=C,shift=shift,sink=sink,core_id=core_id,workers=workers,seed=seed,
              seconds_requested=seconds,build_only=build_only,archived_only=archived_only,
              solver="CP-SAT direct poles with certified closure family",ortools_version=ORTOOLS_VERSION,
              solver_incumbent=False,exact_upper_verified=False,cap_full_replay=False,
              in_archived_30=None,formal_exclusion=False,full_problem_solved=False,source_sha256=digest(__file__))
    stage="build"
    try:
        require(isfinite(seconds) and seconds>0 and type(workers) is int and 1<=workers<2**31 and
                type(seed) is int and 0<=seed<2**31,"invalid solver parameters")
        cp,binaries=load_engine()
        files=[ROOT/"cap-search"/p for p in ("hybrid_any_search.py","any_circuit_search.py","cpsat_search.py",
                                             "allowed_arc_search.py","arc_search.py")]
        files.extend([FAMILY,CHECK,ROOT/"triage-upper/port_filter.py",ROOT/"triage-upper/odd_relations.py",
                      ROOT/"cap_replay_review.py",ROOT/"allowed-upper/replay_allowed.py"])
        if core_id is not None:files.append(ROOT/"triage-upper/eight-corrections.json")
        if archived_only:files.append(MAP_FILE)
        info.update(dependencies_sha256={str(p.relative_to(ROOT)):digest(p) for p in files},engine_sha256=binaries)
        model,arcs,x,virtual,desc=build(C,shift,sink,core_id,cp,archived_only)
        with TemporaryDirectory(dir=output.parent) as tmp:
            pb=Path(tmp)/"model.pb"
            require(model.export_to_file(str(pb)),"model export failed")
            info["model_proto_sha256"]=digest(pb)
        info.update(desc,model_validated=True,build_seconds=monotonic()-t)
        write_json(output.with_suffix(".model.json"),info)
        if build_only:info["status"]="BUILT"
        else:
            stage="solver"
            solver=cp.CpSolver()
            solver.parameters.max_time_in_seconds=seconds
            solver.parameters.num_search_workers=workers
            solver.parameters.random_seed=seed
            solver.parameters.stop_after_first_solution=True
            status=solver.solve(model)
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time,num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts,solver_response=solver.response_stats(),
                        solver_incumbent=status in (cp.FEASIBLE,cp.OPTIMAL))
            require(status!=cp.MODEL_INVALID,"invalid model: "+solver.solution_info())
            if info["solver_incumbent"]:
                stage="physical_or_archived_replay"
                pairs=[(OUT5.index(j),IN5.index(k)) for (j,k),v in virtual.items() if solver.value(v)]
                require(len(pairs)==5 and [j for j,k in sorted(pairs)]==list(range(5)),"bad virtual closure")
                v=[k for j,k in sorted(pairs)]
                require(v in info["closure_family"],"incumbent closure outside family")
                info["selected_closure_normalized"]=v
                save_incumbent(info,output,[e for e,var in zip(arcs,x) if solver.value(var)])
                if archived_only:require(info["cap_full_replay"],"archived-only incumbent lacks 48 replays")
    except Exception as error:info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"]=monotonic()-t
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps({k:v for k,v in info.items() if k!="direct_row_stats"},sort_keys=True),flush=True)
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
    parser.add_argument("--archived-only",action="store_true")
    receipt=run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in receipt else 0)
