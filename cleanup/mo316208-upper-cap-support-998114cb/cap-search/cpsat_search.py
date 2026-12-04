"""Translate the archived 30-map feasibility model to bounded-integer CP-SAT."""
import argparse
import json
from math import isfinite
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

VENDOR = Path(__file__).resolve().parent / "vendor"
if VENDOR.is_dir():
    sys.path.insert(0,str(VENDOR))

import numpy as np
import scipy
from allowed_arc_search import (ARCHIVE_DIR, CHOICES_SHA256, MAP_FILE, MAP_SET_SHA256,
                                ROOT, build, digest, require, validated_maps,
                                verify_incumbent, write_json)

ORTOOLS_VERSION = "9.15.6755"
ALLOW_MODEL_SHA = "04f342d99027e309b98991d35c8fcbe6241232dc54ba33bb7714a7e9964b0540"


def load_engine():
    import ortools
    from ortools.sat.python import cp_model
    require(ortools.__version__==ORTOOLS_VERSION,"unexpected OR-Tools version")
    files = {"cp_model.py":Path(cp_model.__file__), "cp_model_helper":Path(cp_model.cmh.__file__)}
    for binary in sorted((Path(ortools.__file__).parent/".libs").glob("*ortools*")):
        if binary.is_file():
            files[binary.name] = binary
    return cp_model, {name:digest(path) for name,path in files.items()}


def exact_int(value):
    require(isfinite(value) and abs(value)<2**53 and value==int(value),
            "noninteger or unsafe binary64 conversion in input model")
    return int(value)


def row_limits(lower,upper,cp):
    return (cp.INT_MIN if lower==-np.inf else exact_int(lower),
            cp.INT_MAX if upper==np.inf else exact_int(upper))


def translate(problem,cp):
    require(np.all(problem["c"]==0),"CP-SAT adapter requires a feasibility problem")
    model = cp.CpModel()
    variables = [model.new_int_var(exact_int(lo),exact_int(hi),f"v{i}")
                 for i,(lo,hi) in enumerate(zip(problem["bounds"].lb,problem["bounds"].ub))]
    con = problem["constraints"]
    matrix = con.A.tocsr()
    matrix.sort_indices()
    require(matrix.shape==(len(con.lb),len(variables)),"matrix dimensions differ from bounds")
    for r,(lower,upper) in enumerate(zip(con.lb,con.ub)):
        start,end = matrix.indptr[r:r+2]
        ids = matrix.indices[start:end]
        coefficients = [exact_int(x) for x in matrix.data[start:end]]
        expression = cp.LinearExpr.weighted_sum([variables[int(j)] for j in ids],coefficients)
        lo,hi = row_limits(lower,upper,cp)
        model.add_linear_constraint(expression,lo,hi)
    diagnostic = model.validate()
    require(not diagnostic,"invalid CP-SAT model: "+diagnostic)
    return model, variables


def audit_assignment(problem,values):
    bounds, con = problem["bounds"],problem["constraints"]
    require(len(values)==len(bounds.lb),"incorrect assignment length")
    require(all(exact_int(lo)<=v<=exact_int(hi) for v,lo,hi in zip(values,bounds.lb,bounds.ub)),
            "CP-SAT assignment violates a source variable domain")
    mat = con.A.tocsr()
    for r,(lo,hi) in enumerate(zip(con.lb,con.ub)):
        start,end = mat.indptr[r:r+2]
        val = sum(exact_int(w)*values[int(j)] for j,w in
                  zip(mat.indices[start:end],mat.data[start:end]))
        require((lo==-np.inf or exact_int(lo)<=val) and (hi==np.inf or val<=exact_int(hi)),
                f"CP-SAT assignment violates source row {r}")


def run(C, shift, sink, seconds, output, core_id=None, workers=4, seed=0, build_only=False):
    start = monotonic()
    output = Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info = dict(C=C,shift=shift,sink=sink,core_id=core_id,build_only=build_only,workers=workers,
                seed=seed,seconds_requested=seconds,solver="CP-SAT",ortools_version=ORTOOLS_VERSION,
                candidate_found=False,exact_replay_passed=False,formal_exclusion=False,
                full_problem_solved=False,source_sha256=digest(__file__))
    stage = "build"
    try:
        require(isfinite(seconds) and seconds>0,"finite positive wall-time limit required")
        require(type(workers) is int and 1<=workers<2**31,"invalid number of search workers")
        require(type(seed) is int and 0<=seed<2**31,"invalid nonnegative 32-bit seed")
        cp,engine_files = load_engine()
        from replay_allowed import replay_allowed
        paths = {"allowed_arc_search":ROOT/"cap-search/allowed_arc_search.py",
                 "arc_search":ROOT/"cap-search/arc_search.py",
                 "port_filter":ROOT/"triage-upper/port_filter.py",
                 "odd_relations":ROOT/"triage-upper/odd_relations.py",
                 "fixed_cap_replay":ROOT/"cap_replay_review.py","maps":MAP_FILE,
                 "witness_choices":ARCHIVE_DIR/"witness_choices.json",
                 "allowed_replay":ARCHIVE_DIR/"replay_allowed.py"}
        if core_id is not None: paths["corrections"] = ROOT/"triage-upper/eight-corrections.json"
        hashes = {name:digest(path) for name,path in paths.items()}
        require(hashes["allowed_arc_search"]==ALLOW_MODEL_SHA,"unreviewed parent arc model")
        require(hashes["witness_choices"]==CHOICES_SHA256,"lower witness choices differ")
        maps = validated_maps(json.loads(MAP_FILE.read_bytes()))
        info.update(dependencies_sha256=hashes,engine_sha256=engine_files,numpy_version=np.__version__,
                    scipy_version=scipy.__version__,allowed_map_set_sha256=MAP_SET_SHA256)
        problem,arcs,selectors,desc = build(C,shift,sink,maps,core_id)
        model,variables = translate(problem,cp)
        with TemporaryDirectory(dir=output.parent) as directory:
            pb = Path(directory)/"model.pb"
            require(model.export_to_file(str(pb)),"CP-SAT model export failed")
            info["model_proto_sha256"] = digest(pb)
        info.update(desc,model_validated=True,matrix_nonzeros=problem["constraints"].A.nnz,
                    made_integer=int(np.count_nonzero(problem["integrality"]==0)),
                    build_seconds=monotonic()-start)
        write_json(output.with_suffix(".model.json"),info)
        if build_only:
            info["status"] = "BUILT"
        else:
            stage = "solver"
            solver = cp.CpSolver()
            solver.parameters.max_time_in_seconds = seconds
            solver.parameters.num_search_workers = workers
            solver.parameters.random_seed = seed
            status = solver.solve(model)
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time,num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts,solver_response=solver.response_stats(),
                        candidate_found=status in (cp.FEASIBLE,cp.OPTIMAL))
            require(status!=cp.MODEL_INVALID,"CP-SAT reports MODEL_INVALID: "+solver.solution_info())
            if info["candidate_found"]:
                stage = "replay"
                values = [solver.value(v) for v in variables]
                audit_assignment(problem,values)
                info["source_assignment_verified"] = True
                verify_incumbent(np.asarray(values,dtype=np.int64),arcs,selectors,maps,
                                 info,output,replay_allowed)
    except Exception as error:
        info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"] = monotonic()-start
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps(info,sort_keys=True),flush=True)
    return info


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for a in ("C","shift","sink"): parser.add_argument(a,type=int)
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--build-only",action="store_true")
    receipt = run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in receipt else 0)
