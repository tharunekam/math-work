"""Search the subclass with one specified odd quartet and two short neutral tile shapes."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
from time import monotonic

import hybrid_any_search as hybrid
import restricted_cap_search as pinned
from any_circuit_search import IN5, OUT5, ROOT, digest, require, save_incumbent, write_json

INPUT_PINS = {**pinned.PINS, "cap-search/restricted_cap_search.py":
              "195499736ac9c85a687a30ad1ec56b02a37ae8a38d0df091bd8ea9f4a5127b1b"}
SHAPES = ((2, -3, -6), (1, -2, -3, -6))


def validate_row(edges, doubled_midpoint):
    require(len({a for a,b in edges}) == len({b for a,b in edges}) == len(edges),
            "neutral row has a repeated directed slot")
    require(all(a != b and a+b == doubled_midpoint for a,b in edges), "bad midpoint or self-loop")
    require(sum(Fraction(1, b-a) for a,b in edges) == 0, "nonneutral row")


def compatible_with_chains(edges, components):
    # Identify each fixed chain with one contracted vertex. Its tail and head
    # are unique. A residual subset must be a disjoint union of open paths.
    nxt = {components[a]: components[b] for a,b in edges}
    if len(nxt) != len(edges) or len(set(nxt.values())) != len(edges):
        return False
    remaining = set(nxt)
    for v in nxt.keys() - set(nxt.values()):
        while v in remaining:
            remaining.remove(v)
            v = nxt[v]
    return not remaining


def enumerate_tiles(arcs, components):
    support = set(arcs)
    tiles = []
    for a,b in arcs:
        if (a+b) % 2:
            continue
        p = (a+b)//2
        anchor = (b-a)//2
        for shape in SHAPES:
            if anchor % shape[0]:
                continue
            # The first signed half-span is either 2*k or k, with either sign.
            # Its actual directed anchor recovers p, scale and orientation uniquely.
            signed_scale = anchor//shape[0]
            edges = tuple((p-signed_scale*d, p+signed_scale*d) for d in shape)
            if any(e not in support for e in edges):
                continue
            validate_row(edges, 2*p)
            if compatible_with_chains(edges, components):
                tiles.append((p, signed_scale, len(shape), edges))
    return sorted(tiles)


def add_tile_cover(model, arcs, variables, quartet, components, C):
    require(len(quartet) == 4 and set(quartet) <= set(arcs), "quartet must have four supported residual edges")
    S = sum(quartet[0])
    require(S % 2 == 1 and all(a % 2 == C % 2 for a,b in quartet), "expected four forward odd crossings")
    validate_row(quartet, S)
    require(compatible_with_chains(quartet, components), "quartet closes or conflicts with a fixed chain")
    tiles = enumerate_tiles(arcs, components)
    selectors = []
    incidence = defaultdict(list)
    for p,k,length,edges in tiles:
        use = model.new_bool_var(f"tile_{length}_{p}_{k}")
        selectors.append(use)
        for edge in edges:
            incidence[edge].append(use)
    fixed = set(quartet)
    for edge,var in zip(arcs, variables, strict=True):
        if edge in fixed:
            model.add(var == 1)
        else:
            model.add(var == sum(incidence.get(edge, ())))
    catalog_bytes = json.dumps(tiles, separators=(",", ":")).encode()
    stats = dict(tile_count=len(tiles), tile_counts_by_length=dict(Counter(t[2] for t in tiles)),
                 tile_incidence_count=sum(map(len,incidence.values())),
                 even_tile_supported_arcs=len(incidence), other_arcs_forced_off=len(arcs)-len(fixed)-len(incidence),
                 tile_catalog_sha256=sha256(catalog_bytes).hexdigest(), quartet_doubled_midpoint=S,
                 exact_quartet_and_tile_charges_checked=True, arc_cover_rows=len(arcs))
    return tiles, selectors, stats


def run(C, shift, sink, required_quartet, output, seconds=60, core_id=None, workers=4, seed=0, build_only=False):
    start = monotonic()
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    spec = dict(required_edges_file=Path(required_quartet).name, required_edges_file_sha256=None, required_edges=None,
                shapes=SHAPES, orientations=[-1,1], scales="all positive supported scales",
                allow_other_odd_arcs=False)
    info = dict(C=C, shift=shift, sink=sink, core_id=core_id, build_only=build_only, workers=workers, seed=seed,
                seconds_requested=seconds, ortools_version=hybrid.ORTOOLS_VERSION, solver="CP-SAT short tile exact cover",
                scope="specified quartet plus scaled signed triples and four-edge tiles only", restrictions=spec,
                source_sha256=digest(__file__), expected_input_sha256=INPUT_PINS, dependencies_sha256={},
                solver_incumbent=False, exact_upper_verified=False, in_archived_30=None, cap_full_replay=False,
                formal_exclusion=False, full_problem_solved=False)
    stage = "input"
    try:
        quartet = pinned.read_required_edges(required_quartet, spec)
        for name, expected in INPUT_PINS.items():
            info["dependencies_sha256"][name] = digest(ROOT/name)
            require(info["dependencies_sha256"][name] == expected, f"frozen input hash mismatch: {name}")
        require(isfinite(seconds) and seconds > 0 and type(workers) is int and 1 <= workers < 2**31
                and type(seed) is int and 0 <= seed < 2**31, "invalid solver parameters")
        stage = "build"
        cp, info["engine_sha256"] = hybrid.load_engine()
        model, arcs, variables, virtual, desc = hybrid.build(C, shift, sink, core_id, cp)
        components, *_ = hybrid.frozen.free_chains(C, shift, sink, core_id)
        info.update(desc, hybrid_variables=len(model.proto.variables), hybrid_constraints=len(model.proto.constraints),
                    hybrid_model_proto_sha256=pinned.proto_digest(model, output.parent))
        tiles, selectors, stats = add_tile_cover(model, arcs, variables, quartet, components, C)
        diagnostic = model.validate()
        require(not diagnostic, "invalid tile model: " + diagnostic)
        info.update(stats, variables=len(model.proto.variables), constraints=len(model.proto.constraints),
                    model_proto_sha256=pinned.proto_digest(model, output.parent), model_validated=True,
                    build_seconds=monotonic()-start)
        require(info["variables"] == info["hybrid_variables"] + len(tiles) and
                info["constraints"] == info["hybrid_constraints"] + len(arcs), "unexpected cover model size")
        write_json(output.with_suffix(".model.json"), info)
        if build_only:
            info["status"] = "BUILT"
        else:
            stage = "solver"
            solver = cp.CpSolver()
            solver.parameters.max_time_in_seconds = seconds
            solver.parameters.num_search_workers = workers
            solver.parameters.random_seed = seed
            solver.parameters.stop_after_first_solution = True
            status = solver.solve(model)
            info.update(status=solver.status_name(status), solver_seconds=solver.wall_time,
                        deterministic_time=solver.deterministic_time, num_branches=solver.num_branches,
                        num_conflicts=solver.num_conflicts, solver_response=solver.response_stats(),
                        solver_incumbent=status in (cp.OPTIMAL, cp.FEASIBLE))
            require(status != cp.MODEL_INVALID, "invalid model: " + solver.solution_info())
            if info["solver_incumbent"]:
                stage = "physical_or_archived_replay"
                chosen = [t for t,v in zip(tiles,selectors,strict=True) if solver.value(v)]
                selected = [e for e,v in zip(arcs,variables,strict=True) if solver.value(v)]
                covered = list(quartet)
                for p,k,length,edges in chosen:
                    validate_row(edges, 2*p)
                    covered.extend(edges)
                require(Counter(covered) == Counter(selected), "tile decomposition disagrees with residual arcs")
                closure = [e for e,v in virtual.items() if solver.value(v)]
                require(len(closure) == 5 and {a for a,b in closure} == set(OUT5) and
                        {b for a,b in closure} == set(IN5), "virtual closure is not a matching")
                info.update(selected_tiles=chosen, selected_virtual_closures=closure)
                save_incumbent(info, output, selected)
    except Exception as error:
        info.update(failure_stage=stage, error=f"{type(error).__name__}: {error}")
    info["total_seconds"] = monotonic() - start
    write_json(output.with_suffix(".receipt.json"), info)
    print(json.dumps({k:info[k] for k in ("status","failure_stage","error","tile_count","model_proto_sha256",
                                          "exact_upper_verified","cap_full_replay") if k in info}, sort_keys=True))
    return info


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("C","shift","sink"):
        parser.add_argument(name,type=int)
    parser.add_argument("--required-quartet", type=Path, required=True, help="JSON array of four odd-midpoint arcs")
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--build-only",action="store_true")
    result=run(**vars(parser.parse_args()))
    raise SystemExit(1 if "failure_stage" in result else 0)
