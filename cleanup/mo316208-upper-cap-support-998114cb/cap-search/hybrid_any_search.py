"""Direct integer pole equations when safe, exact modular equations otherwise."""
import argparse
from collections import defaultdict
from math import gcd,isfinite,lcm
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import any_circuit_search as frozen
from any_circuit_search import ORTOOLS_VERSION,ROOT,digest,load_engine,require,save_incumbent,write_json

BASE_SHA="0bf8a9fca6cd003ae172a271228331f0a8abe3fd4df9c76f703222146e9fb275"
I64_MAX=(1<<63)-1


def coefficients(differences):
    common=lcm(*(abs(d) for d in differences))
    weights=[common//d for d in differences]
    divisor=gcd(*weights)
    return common,divisor,[w//divisor for w in weights]


def direct_safe(weights,cp):
    positive=sum(w for w in weights if w>0)
    magnitude=-sum(w for w in weights if w<0)
    if max(positive,magnitude)>=I64_MAX:
        return False
    # Conservative fast path. Larger signed activities may fit int64 yet
    # exceed OR-Tools' internal safety margins; ask its validator explicitly.
    if positive+magnitude<1<<61:
        return True
    probe=cp.CpModel()
    xs=[probe.new_bool_var("") for _ in weights]
    probe.add(cp.LinearExpr.weighted_sum(xs,weights)==0)
    return not probe.validate()


def build(C,shift,sink,core,cp):
    require(digest(frozen.__file__)==BASE_SHA,"unrestricted circuit source pin changed")
    base,arcs,old_x,old_virtual,info=frozen.build(C,shift,sink,core,cp)
    groups=defaultdict(list)
    for i,(a,b) in enumerate(arcs):groups[a+b].append(i)
    direct={}
    stats={}
    for s,ix in sorted(groups.items()):
        L,g,weights=coefficients([arcs[i][1]-arcs[i][0] for i in ix])
        use=direct_safe(weights,cp)
        if use:direct[s]=weights
        stats[s]=dict(lcm=L,gcd=g,terms=len(ix),max_abs=max(map(abs,weights)),
                      positive=sum(w for w in weights if w>0),
                      negative_abs=-sum(w for w in weights if w<0),direct=use)

    # Rebuild the pinned protobuf, preserving variable names, integer domains
    # and each original non-replaced constraint. Quotient auxiliary variables
    # have exactly one occurrence; remove them with their modular equations.
    model=cp.CpModel()
    remap={}
    removed={}
    for i,v in enumerate(base.proto.variables):
        if v.name.startswith("pole_"):
            _,s,md=v.name.split("_")
            if int(s) in direct:
                removed[i]=(int(s),int(md))
                continue
        lo,hi=v.domain
        remap[i]=model.new_int_var(lo,hi,v.name)
    used=set()
    for ct in base.proto.constraints:
        require(not list(ct.enforcement_literal),"unexpected reified source constraint")
        if ct.has_linear():
            eq=ct.linear
            ids=list(eq.vars)
            ws=list(eq.coeffs)
            lo,hi=eq.domain
            dropped=[i for i in ids if i in removed]
            if dropped:
                require(len(dropped)==1 and dropped[0] not in used and lo==hi==0,
                        "modular auxiliary occurs outside its unique zero equation")
                q=dropped[0]
                s,md=removed[q]
                require(abs(dict(zip(ids,ws))[q])==md and set(ids)-{q}<=set(groups[s]),
                        "unexpected modular row bounds, indices or coefficient")
                used.add(q)
                continue
            expr=cp.LinearExpr.weighted_sum([remap[i] for i in ids],ws)
            model.add_linear_constraint(expr,lo,hi)
        elif ct.has_circuit():
            c=ct.circuit
            model.add_circuit([(a,b,remap[v]) for a,b,v in zip(c.tails,c.heads,c.literals)])
        elif ct.has_bool_or() or ct.has_bool_and():
            literals=ct.bool_or.literals if ct.has_bool_or() else ct.bool_and.literals
            bools=[remap[v] if v>=0 else ~remap[-v-1] for v in literals]
            if ct.has_bool_or(): model.add_bool_or(bools)
            else: model.add_bool_and(bools)
        else:
            raise ValueError("unhandled frozen constraint type")
    require(used==set(removed),"quotient variable did not occur in its pole equation")
    x=[remap[v.index] for v in old_x]
    virtual={key:remap[v.index] for key,v in old_virtual.items()}
    for s,ws in direct.items():
        model.add(cp.LinearExpr.weighted_sum([x[i] for i in groups[s]],ws)==0)
    diagnostic=model.validate()
    require(not diagnostic,"invalid hybrid model: "+diagnostic)
    base_var,base_row=info["variables"],info["constraints"]
    info.update(base_variables=base_var,base_constraints=base_row,
                base_modular_equations=info["modular_equations"],removed_modular_equations=len(used),
                modular_equations=info["modular_equations"]-len(used),direct_equations=len(direct),
                retained_crt_poles=sorted(set(groups)-set(direct)),direct_row_stats=stats,
                variables=len(model.proto.variables),constraints=len(model.proto.constraints))
    require(info["variables"]==base_var-len(used) and
            info["constraints"]==base_row-len(used)+len(direct),"source replacement counts differ")
    return model,arcs,x,virtual,info


def run(C,shift,sink,seconds,output,core_id=None,workers=4,seed=0,build_only=False):
    start=monotonic()
    output=Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=C,shift=shift,sink=sink,core_id=core_id,workers=workers,seed=seed,
              seconds_requested=seconds,build_only=build_only,solver="CP-SAT hybrid exact pole equations",
              ortools_version=ORTOOLS_VERSION,solver_incumbent=False,exact_upper_verified=False,
              cap_full_replay=False,in_archived_30=None,formal_exclusion=False,full_problem_solved=False,
              source_sha256=digest(__file__))
    stage="build"
    try:
        require(isfinite(seconds) and seconds>0 and type(workers) is int and 1<=workers<2**31 and
                type(seed) is int and 0<=seed<2**31,"invalid solver parameters")
        cp,binaries=load_engine()
        files=[ROOT/"cap-search"/f for f in ("any_circuit_search.py","cpsat_search.py","allowed_arc_search.py","arc_search.py")]
        files.extend([ROOT/"triage-upper/port_filter.py",ROOT/"triage-upper/odd_relations.py",
                      ROOT/"cap_replay_review.py",ROOT/"allowed-upper/replay_allowed.py"])
        if core_id is not None:files.append(ROOT/"triage-upper/eight-corrections.json")
        info.update(dependencies_sha256={str(p.relative_to(ROOT)):digest(p) for p in files},
                    engine_sha256=binaries)
        model,arcs,x,virtual,desc=build(C,shift,sink,core_id,cp)
        with TemporaryDirectory(dir=output.parent) as tmp:
            pb=Path(tmp)/"model.pb"
            require(model.export_to_file(str(pb)),"model export failed")
            info["model_proto_sha256"]=digest(pb)
        info.update(desc,model_validated=True,build_seconds=monotonic()-start)
        write_json(output.with_suffix(".model.json"),info)
        if build_only:info["status"]="BUILT"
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
                require(len(closure)==5 and {j for j,k in closure}==set(frozen.OUT5) and
                        {k for j,k in closure}==set(frozen.IN5),"virtual closure is not a matching")
                info["selected_virtual_closures"]=closure
                save_incumbent(info,output,[e for e,v in zip(arcs,x) if solver.value(v)])
    except Exception as error: info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"]=monotonic()-start
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps({k:v for k,v in info.items() if k!="direct_row_stats"},sort_keys=True),flush=True)
    return info


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("C","shift","sink"):parser.add_argument(name,type=int)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--build-only",action="store_true")
    receipt=run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in receipt else 0)
