"""Search a selected subclass of the frozen hybrid physical upper-cap model."""
import argparse
import hashlib
import json
from math import isfinite
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

import hybrid_any_search as hybrid
from any_circuit_search import IN5, OUT5, ROOT, digest, require, save_incumbent, write_json

# Exact research inputs of the frozen model and its positive replay.
PINS = {
    "cap-search/hybrid_any_search.py": "fd1667fe84190e5d1f9f3923728e869d2ea58a94cc0cefde41d9b78d1b2e1a43",
    "cap-search/any_circuit_search.py": "0bf8a9fca6cd003ae172a271228331f0a8abe3fd4df9c76f703222146e9fb275",
    "cap-search/cpsat_search.py": "b5cd0e13592cbec84f44da17cb357783b35fde4737ac25489a5b3d7804de6836",
    "cap-search/allowed_arc_search.py": "04f342d99027e309b98991d35c8fcbe6241232dc54ba33bb7714a7e9964b0540",
    "cap-search/arc_search.py": "61438d0697ca9a3611b36fe173b63f0303637c0128955cb375063587d7085d14",
    "triage-upper/port_filter.py": "5ac161b1d05ce38eff972815a3a44546492551572bd956aa0a9999aca96a35f0",
    "triage-upper/odd_relations.py": "554a047983b6f684c835eb80f1617ba9915d8d74f74105ee8f3530127e70dd71",
    "triage-upper/eight-corrections.json": "f9fce0054c1f8347aee4d216809a9a08d88f25ba2e56d893d4e61a12ce95bbf8",
    "allowed-upper/replay_allowed.py": "c425b8ca0a4405b3409f163b18913672076f457605b00befee78b0b9b54a4320",
    "cap_replay_review.py": "b081449a751ff2a6241328e0c90b40fc1c8402f10a24e121d7b4202b89536e19",
    "allowed-upper/allowed_maps.json": "905e92e56799c4f74e45531053dcb9712ee544dcde6f9938e5a982da20985c3e",
    "allowed-upper/witness_choices.json": "8c035e7069149e7a7adaed13c6b3b8afb2c842dcac42b9286dbaef853c9d8cdb",
    "allowed-upper/inputs/normal-port-menu.json": "0cdd427febc3cd3e94e6aa0b039ccf426e1fe0030ecefae4783be966d3d816b7",
    "allowed-upper/inputs/normal-target-spins.json": "94553f6ea5c763a0d165ac46c5f2aa96b9c0017e4b29a3994acea8d3f4ec3c95",
}


def read_required_edges(path, restrictions):
    if path is None:
        return []
    raw = Path(path).read_bytes()
    restrictions["required_edges_file_sha256"] = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    require(isinstance(data, list), "expected a JSON array of residual [tail, head] pairs")
    edges = []
    for pair in data:
        require(isinstance(pair, list) and len(pair) == 2 and
                all(type(n) is int and n >= 0 for n in pair) and pair[0] != pair[1],
                "expected distinct nonnegative integer endpoints in every directed edge")
        edges.append(tuple(pair))
    require(len(edges) == len(set(edges)), "duplicate required directed edge")
    restrictions["required_edges"] = data
    return edges


def reverse_crossing(edge, C):
    tail, head = edge
    return tail % 2 != C % 2 and head % 2 == C % 2


def apply_restrictions(model, C, arcs, variables, required, no_reverse_crossings):
    by_edge = dict(zip(arcs, variables, strict=True))
    missing = set(required) - by_edge.keys()
    require(not missing, f"required edge is absent from the propagated residual graph: {sorted(missing)}")
    forbidden = [edge for edge in arcs if no_reverse_crossings and reverse_crossing(edge, C)]
    conflicts = set(required).intersection(forbidden)
    require(not conflicts, f"required edges conflict with --no-reverse-crossings: {sorted(conflicts)}")
    for edge in forbidden:
        model.add(by_edge[edge] == 0)
    for edge in required:
        model.add(by_edge[edge] == 1)
    return len(forbidden)


def proto_digest(model, directory):
    with TemporaryDirectory(dir=directory) as tmp:
        path = Path(tmp) / "model.pb"
        require(model.export_to_file(str(path)), "failed to export model protobuf")
        return digest(path)


def run(C, shift, sink, seconds, output, core_id=None, workers=4, seed=0,
        build_only=False, no_reverse_crossings=False, required_edges=None):
    start = monotonic()
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    restrictions = {"no_reverse_crossings": no_reverse_crossings,
                    "required_edges_file": Path(required_edges).name if required_edges is not None else None,
                    "required_edges_file_sha256": None, "required_edges": None if required_edges is not None else []}
    info = dict(C=C, shift=shift, sink=sink, core_id=core_id, workers=workers, seed=seed,
                seconds_requested=seconds, build_only=build_only, solver="CP-SAT restricted hybrid physical cap",
                ortools_version=hybrid.ORTOOLS_VERSION, restrictions=restrictions,
                source_sha256=digest(__file__), expected_input_sha256=PINS, dependencies_sha256={},
                solver_incumbent=False, exact_upper_verified=False, cap_full_replay=False, in_archived_30=None,
                formal_exclusion=False, full_problem_solved=False)
    stage = "input"
    try:
        edges = read_required_edges(required_edges, restrictions)
        for name, expected in PINS.items():
            actual = digest(ROOT / name)
            info["dependencies_sha256"][name] = actual
            require(actual == expected, f"frozen input hash mismatch: {name}")
        require(isfinite(seconds) and seconds > 0 and type(workers) is int and 1 <= workers < 2**31
                and type(seed) is int and 0 <= seed < 2**31, "invalid solver parameters")
        stage = "build"
        cp, info["engine_sha256"] = hybrid.load_engine()
        model, arcs, variables, virtual, desc = hybrid.build(C, shift, sink, core_id, cp)
        info.update(desc, hybrid_constraints=len(model.proto.constraints),
                    hybrid_model_proto_sha256=proto_digest(model, output.parent))
        forbidden_count = apply_restrictions(model, C, arcs, variables, edges, no_reverse_crossings)
        diagnostic = model.validate()
        require(not diagnostic, "invalid restricted model: " + diagnostic)
        info.update(constraints=len(model.proto.constraints), forbidden_reverse_arc_count=forbidden_count,
                    required_arc_count=len(edges), model_validated=True, build_seconds=monotonic()-start,
                    model_proto_sha256=proto_digest(model, output.parent))
        require(info["constraints"] == info["hybrid_constraints"] + forbidden_count + len(edges),
                "unexpected number of added constraints")
        write_json(output.with_suffix(".model.json"), info)
        if build_only:
            info["status"] = "BUILT"
        else:
            stage = "solver"
            solver = cp.CpSolver()
            solver.parameters.num_search_workers = workers
            solver.parameters.random_seed = seed
            solver.parameters.max_time_in_seconds = seconds
            solver.parameters.stop_after_first_solution = True
            status = solver.solve(model)
            info.update(status=solver.status_name(status), solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time, num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts, solver_response=solver.response_stats(),
                        solver_incumbent=status in (cp.OPTIMAL, cp.FEASIBLE))
            require(status != cp.MODEL_INVALID, "invalid model: " + solver.solution_info())
            if info["solver_incumbent"]:
                stage = "physical_or_archived_replay"
                selected = [e for e, var in zip(arcs, variables, strict=True) if solver.value(var)]
                require(set(edges) <= set(selected) and
                        not (no_reverse_crossings and any(reverse_crossing(e, C) for e in selected)),
                        "incumbent violates the declared physical restrictions")
                closure = [edge for edge, var in virtual.items() if solver.value(var)]
                require(len(closure) == 5 and {j for j, k in closure} == set(OUT5) and
                        {k for j, k in closure} == set(IN5), "virtual closure is not a matching")
                info["selected_virtual_closures"] = closure
                save_incumbent(info, output, selected)
    except Exception as error:
        info.update(failure_stage=stage, error=f"{type(error).__name__}: {error}")
    info["total_seconds"] = monotonic() - start
    write_json(output.with_suffix(".receipt.json"), info)
    print(json.dumps({k: info[k] for k in ("status", "failure_stage", "error", "model_proto_sha256",
                                           "solver_incumbent", "exact_upper_verified", "cap_full_replay")
                      if k in info}, sort_keys=True))
    return info


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("C", "shift", "sink"):
        parser.add_argument(name, type=int)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--core-id", type=int, choices=range(6))
    parser.add_argument("--no-reverse-crossings", action="store_true")
    parser.add_argument("--required-edges", type=Path, help="JSON array of directed residual high-to-high edges")
    result = run(**vars(parser.parse_args()))
    raise SystemExit(1 if "failure_stage" in result else 0)
