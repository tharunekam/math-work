"""Use one Hamiltonian-circuit constraint over the contracted upper-cap chains."""
import argparse
import json
from math import isfinite
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from cpsat_search import (ALLOW_MODEL_SHA, ARCHIVE_DIR, CHOICES_SHA256, MAP_FILE,
                          MAP_SET_SHA256, ORTOOLS_VERSION, ROOT, audit_assignment, build,
                          digest, exact_int, load_engine, np, require, scipy, translate,
                          validated_maps, verify_incumbent, write_json)
from allowed_arc_search import SOURCES, EXITS, chains, fronts, motif_edges
from scipy.optimize import LinearConstraint

CPSAT_SHA = "b5cd0e13592cbec84f44da17cb357783b35fde4737ac25489a5b3d7804de6836"


def chain_ids(info):
    C,shift,sink,core=(info[k] for k in ("C","shift","sink","core_id"))
    slots,front=fronts(C)
    motif=motif_edges(shift,core)
    graph=front|dict(motif)|{sink:EXITS[0]}
    outs=slots[0]-{a for a,b in motif}-{sink}
    ins=slots[1]-{b for a,b in motif}
    comp,heads,_=chains(graph,outs|ins)
    require(len(heads)==info["chain_components"],"contracted-chain count differs")
    return comp


def without_ranks(problem,arc_chains,rank0,nc):
    con=problem["constraints"]
    mat=con.A.tocsr()
    dropped, keep=set(), []
    for r in range(mat.shape[0]):
        start,end=mat.indptr[r:r+2]
        ids=mat.indices[start:end]
        if not np.any((ids>=rank0)&(ids<rank0+nc)):
            keep.append(r)
            continue
        edge_ids=[int(v) for v in ids if v<len(arc_chains)]
        require(len(edge_ids)==1,"rank row has no unique directed arc")
        e=edge_ids[0]
        a,b=arc_chains[e]
        terms={int(j):exact_int(w) for j,w in zip(ids,mat.data[start:end])}
        require(e not in dropped and terms=={rank0+a:1,rank0+b:-1,e:nc}
                and con.lb[r]==-np.inf and con.ub[r]==nc-1,"unexpected rank inequality")
        dropped.add(e)
    require(dropped==set(range(len(arc_chains))),"rank removal did not cover every real arc")
    return {**problem,"constraints":LinearConstraint(mat[keep,:],con.lb[keep],con.ub[keep])},keep


def circuit_model(problem,arcs,selectors,maps,info,cp):
    comp=chain_ids(info)
    nc=info["chain_components"]
    real=[(comp[a],comp[b]) for a,b in arcs]
    require(all(a!=b for a,b in real),"real self-loop after contraction")
    require(selectors==list(range(len(arcs),len(arcs)+len(maps))),"selector block shifted")
    rank0=len(arcs)+len(maps)+nc
    reduced,keep=without_ranks(problem,real,rank0,nc)
    model,variables=translate(reduced,cp)
    entries=[(a,b,variables[i]) for i,(a,b) in enumerate(real)]
    virtual=[]
    for i in info["eligible_maps"]:
        u=maps[i]
        for j,exit_node in enumerate(EXITS):
            a=comp[exit_node]
            b=comp[SOURCES[(u.index(j)+1)%6]]
            require(a!=b,"eligible map closes a virtual self-loop")
            virtual.append((a,b,selectors[i]))
            entries.append((a,b,variables[selectors[i]]))
    # CP-SAT only sees nodes present in the sparse input. An omitted chain
    # has no admissible incident edge and cannot form a Hamiltonian solution.
    covered={n for a,b,_ in entries for n in (a,b)}
    missing=set(range(nc))-covered
    if missing:
        # A false outgoing edge merely registers each unsupported node in the
        # circuit. It cannot give that node a selected predecessor or successor.
        absent=model.new_bool_var("unavailable")
        model.add(absent==0)
        for n in sorted(missing): entries.append((n,(n+1)%nc,absent))
    model.add_circuit(entries)
    diagnostic=model.validate()
    require(not diagnostic,"invalid circuit model: "+diagnostic)
    details=dict(rank_rows_removed=len(arcs),retained_linear_rows=len(keep),
                 virtual_arcs=len(virtual),circuit_nodes=nc,missing_incident_nodes=sorted(missing),
                 rank_variable_start=rank0,circuit_proto_constraints=len(model.proto.constraints))
    return model,variables,real,rank0,details


def restore_ranks(values,real,nc,rank0):
    nxt,prev={},set()
    for e,(a,b) in enumerate(real):
        if values[e]:
            require(values[e]==1 and a not in nxt and b not in prev,"selected real degree")
            nxt[a]=b
            prev.add(b)
    seen=set()
    for start in sorted(set(range(nc))-prev):
        p=start
        rank=0
        while True:
            require(p not in seen,"repeated real-chain node")
            seen.add(p)
            values[rank0+p]=rank
            if p not in nxt: break
            p=nxt[p]
            rank+=1
    require(len(seen)==nc,"detached directed real cycle")


def run(C,shift,sink,seconds,output,core_id=None,workers=4,seed=0,build_only=False):
    start=monotonic()
    output=Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=C,shift=shift,sink=sink,core_id=core_id,workers=workers,seed=seed,
              seconds_requested=seconds,build_only=build_only,candidate_found=False,
              exact_replay_passed=False,formal_exclusion=False,full_problem_solved=False,
              solver="CP-SAT AddCircuit",ortools_version=ORTOOLS_VERSION,source_sha256=digest(__file__))
    stage="build"
    try:
        require(isfinite(seconds) and seconds>0 and type(workers) is int and 1<=workers<2**31
                and type(seed) is int and 0<=seed<2**31,"invalid solver parameters")
        cp,engine=load_engine()
        from replay_allowed import replay_allowed
        paths={"rank_adapter":ROOT/"cap-search/cpsat_search.py",
               "allowed_arc_search":ROOT/"cap-search/allowed_arc_search.py",
               "arc_search":ROOT/"cap-search/arc_search.py","port_filter":ROOT/"triage-upper/port_filter.py",
               "odd_relations":ROOT/"triage-upper/odd_relations.py",
               "fixed_cap_replay":ROOT/"cap_replay_review.py","maps":MAP_FILE,
               "witness_choices":ARCHIVE_DIR/"witness_choices.json","allowed_replay":ARCHIVE_DIR/"replay_allowed.py"}
        if core_id is not None: paths["corrections"]=ROOT/"triage-upper/eight-corrections.json"
        hashes={k:digest(v) for k,v in paths.items()}
        require((hashes["rank_adapter"],hashes["allowed_arc_search"],hashes["witness_choices"])==
                (CPSAT_SHA,ALLOW_MODEL_SHA,CHOICES_SHA256),"parent or witness pin changed")
        maps=validated_maps(json.loads(MAP_FILE.read_bytes()))
        info.update(dependencies_sha256=hashes,engine_sha256=engine,numpy_version=np.__version__,
                    scipy_version=scipy.__version__,allowed_map_set_sha256=MAP_SET_SHA256)
        problem,arcs,selectors,desc=build(C,shift,sink,maps,core_id)
        model,variables,real,rank0,detail=circuit_model(problem,arcs,selectors,maps,desc,cp)
        with TemporaryDirectory(dir=output.parent) as tmp:
            pb=Path(tmp)/"model.pb"
            require(model.export_to_file(str(pb)),"model export failed")
            info["model_proto_sha256"]=digest(pb)
        info.update(desc,**detail,model_validated=True,build_seconds=monotonic()-start,
                    source_matrix_nonzeros=problem["constraints"].A.nnz)
        write_json(output.with_suffix(".model.json"),info)
        if build_only:
            info["status"]="BUILT"
        else:
            stage="solver"
            solver=cp.CpSolver()
            solver.parameters.max_time_in_seconds=seconds
            solver.parameters.num_search_workers=workers
            solver.parameters.random_seed=seed
            status=solver.solve(model)
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time,num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts,solver_response=solver.response_stats(),
                        candidate_found=status in (cp.OPTIMAL,cp.FEASIBLE))
            require(status!=cp.MODEL_INVALID,"CP-SAT reports invalid model: "+solver.solution_info())
            if info["candidate_found"]:
                stage="replay"
                values=[solver.value(v) for v in variables]
                restore_ranks(values,real,desc["chain_components"],rank0)
                audit_assignment(problem,values)
                info.update(real_chain_ranks_reconstructed=True,source_assignment_verified=True)
                verify_incumbent(np.asarray(values,dtype=np.int64),arcs,selectors,maps,
                                 info,output,replay_allowed)
    except Exception as error:
        info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"]=monotonic()-start
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps(info,sort_keys=True),flush=True)
    return info


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("C","shift","sink"): parser.add_argument(name,type=int)
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--build-only",action="store_true")
    receipt=run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in receipt else 0)
