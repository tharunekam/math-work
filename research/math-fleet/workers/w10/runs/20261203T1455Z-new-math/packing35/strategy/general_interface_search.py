"""Bounded exact-extension search of the OTHER 39 hole-budget orbits.

The C3333X3 case is explicitly excluded because another agent owns its search.
Shared original cuts are lifted with the required exact-three-hole guard.
New exact geometry cores contain actual holes, so require no catalog guard.
All raw UNSAT reports remain computational research, never kernel receipts.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import argparse
import gzip
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
from pysat.solvers import Solver

import interface_model as old_interface
import general_interface_model as general
from general_interface_symmetry import GeneralSymmetry
from general_quadrant_oracle import GeneralQuadrantOracle
from blocker_lifting import BlockerLifter
import signed_model as m

ROOT = Path(__file__).resolve().parent
OUT = Path("/tmp/w10-180210011b6a-packing/strategy/general-budget")
SMALL = ROOT / "general-budget-results"
SEED_PATHS = (
    Path("/tmp/w10-180210011b6a-packing/strategy/lazy-interface/cuts.jsonl"),
    Path("/tmp/w10-180210011b6a-packing/strategy/lazy-oracle/parents.jsonl"),
    Path("/tmp/w10-180210011b6a-packing/strategy/blocker-lifting/lifted-cores.jsonl"),
    ROOT.parent / "lean-audit/core-strengthening/20261203T162653Z/ready-clauses.jsonl",
)


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".new")
    temporary.write_text(json.dumps(obj, indent=2) + "\n")
    temporary.replace(path)


def read_seed_records(model):
    old = old_interface.build()
    mapping = {i: i for i in range(1, 757)}
    mapping.update({v: model["holes"][p] for p, v in old["cross_holes"].items()})
    for q, rows in enumerate(old["flags"]):
        new = {r["catalog_index"]: r["flag"] for r in model["flags"][q]}
        mapping.update({r["flag"]: new[r["catalog_index"]] for r in rows})
    manifest, records = [], []
    for path in SEED_PATHS:
        data = path.read_bytes()
        assert data.endswith(b"\n")
        manifest.append(dict(path=str(path), bytes=len(data), sha256=sha256(data).hexdigest()))
        for line_number, line in enumerate(data.splitlines(), 1):
            row = json.loads(line)
            if path.name == "parents.jsonl" and row["kind"] not in ("exact-quadrant-core", "initial-exact-core"):
                continue
            if "quadrant" not in row:
                continue
            q = row["quadrant"]
            clause = row.get("lifted_clause", row.get("clause"))
            assert clause is not None
            translated = [mapping[abs(lit)] if lit > 0 else -mapping[abs(lit)] for lit in clause]
            # The old subproblem's exactly-three-hole catalog is a real
            # prerequisite even if an extracted core omitted its pattern flag.
            guard = [-model["quadrant_count_bits"][q][2], model["quadrant_count_bits"][q][3]]
            records.append(dict(kind="guarded-c3333-local-lemma", source=str(path), source_line=line_number,
                                source_quadrant=q, clause=guard + translated))
    return records, manifest


def compress_hole_context(model, q, clause, true):
    """A valid shorter conditional consequence, with all guards explicit.

    If this corner has an exact catalog flag, that flag fixes every hole bit.
    Otherwise asserting all current holes plus an upper bound at their count
    fixes the complete hole set. Both implications hold in every full packing.
    Keep the original unguarded core too; this is an additional consequence.
    """
    qhole_ids = {model["holes"][p] for p in m.QUADS[q]}
    context_literals = [v for v in clause if abs(v) in qhole_ids]
    if not context_literals:
        return None
    residual = [v for v in clause if abs(v) not in qhole_ids]
    selected = [r for r in model["flags"][q] if r["flag"] in true]
    if selected:
        assert len(selected) == 1
        row = selected[0]
        actual = {p for p in m.QUADS[q] if model["holes"][p] in true}
        assert actual == set(map(tuple, row["holes"]))
        guard = [-row["flag"]]
        kind = "exact-pattern-hole-context"
    else:
        actual_ids = sorted(qhole_ids & true)
        k = len(actual_ids)
        assert k < len(model["quadrant_count_bits"][q])
        guard = [model["quadrant_count_bits"][q][k]] + [-v for v in actual_ids]
        kind = "exact-hole-set-cardinality-context"
    combined = sorted(set(residual + guard))
    assert all((v > 0) != (abs(v) in true) for v in combined)
    if len(combined) >= len(set(clause)):
        return None
    return dict(kind=kind, quadrant=q, original_clause=clause, clause=combined,
                removed_hole_literals=context_literals, context_guard=guard)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=600)
    parser.add_argument("--oracle-conflicts", type=int, default=10000)
    parser.add_argument("--max-candidates", type=int, default=10000)
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    SMALL.mkdir(exist_ok=True)
    (OUT / "candidates").mkdir(exist_ok=True)
    model = general.build()
    unscoped_hash = general.cnf_hash(model)
    # Negation of all four exact-three budgets. This case is being handled
    # independently, and must be included before claiming a whole-root result.
    exclusion = [lit for bits in model["quadrant_count_bits"] for lit in (-bits[2], bits[3])]
    model["clauses"].append(exclusion)
    scoped_hash = general.cnf_hash(model)
    symmetry = GeneralSymmetry(model)
    lifter = BlockerLifter(model)
    seeds, seed_manifest = read_seed_records(model)
    started_utc = datetime.now(timezone.utc).isoformat()
    start = time.monotonic()
    deadline = start + args.seconds
    added, seen = [], set()
    parent_count = 0
    candidate_count = 0
    limited_calls = 0
    statuses = Counter()
    outcome = "UNKNOWN"
    metadata = dict(started_utc=started_utc, wall_budget_seconds=args.seconds,
                    unscoped_interface_cnf_sha256=unscoped_hash,
                    scoped_base_cnf_sha256=scoped_hash, excluded_case="C3333X3",
                    excluded_case_clause=exclusion, prior_seed_files=seed_manifest,
                    source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                    symmetry=symmetry.manifest(), variables=model["variables"],
                    base_clauses=len(model["clauses"]), whole_root_solved=False,
                    proof_certificate_available=False,
                    scope="Other39budget orbits only; C3333X3 is explicitly excluded and remains required for a full size35 refutation.")
    save(SMALL / "input.json", metadata)
    with Solver(name="cadical300", bootstrap_with=model["clauses"], use_timer=True) as master, \
            GeneralQuadrantOracle(model) as oracle, \
            (OUT / "parents.jsonl").open("w") as parents:
        master.configure({"seed": 0})
        save(SMALL / "oracle-manifest.json", oracle.manifest())

        def insert(record):
            nonlocal parent_count
            parent_count += 1
            record = dict(record, parent_id=parent_count)
            parent_new = 0
            for image in symmetry.orbit(record["clause"]):
                key = tuple(image["clause"])
                if any(-v in key for v in key) or key in seen:
                    continue
                seen.add(key)
                added.append(image["clause"])
                master.add_clause(image["clause"])
                parent_new += 1
            record["new_distinct_d4_clauses"] = parent_new
            parents.write(json.dumps(record, separators=(",", ":")) + "\n")
            return parent_new

        for seed in seeds:
            insert(seed)
        parents.flush()
        metadata["initial_seed_parents"] = len(seeds)
        metadata["initial_added_clauses"] = len(added)
        save(SMALL / "input.json", metadata)
        print(json.dumps(dict(stage="initialized", seeded=len(added), seconds=time.monotonic()-start)), flush=True)
        while time.monotonic() < deadline and candidate_count < args.max_candidates:
            master.conf_budget(10000)
            verdict = master.solve_limited()
            limited_calls += 1
            progress = dict(elapsed_seconds=time.monotonic()-start, candidate_count=candidate_count,
                            added_clauses=len(added), master_limited_calls=limited_calls,
                            master_stats=master.accum_stats(), oracle_statuses=dict(statuses),
                            status="UNKNOWN" if verdict is None else "SAT_INTERFACE" if verdict else "UNSAT_REPORTED")
            save(SMALL / "progress.json", progress)
            if verdict is None:
                continue
            if verdict is False:
                outcome = "UNSAT_REPORTED_OTHER39"
                break
            assignment = master.get_model()
            true = {v for v in assignment if v > 0}
            assert all(any((v > 0) == (abs(v) in true) for v in clause) for clause in added)
            witness = general.verify(model, assignment)
            assert any(row["hole_count"] != 3 for row in witness["quadrants"])
            candidate_count += 1
            record = dict(candidate=candidate_count, witness=witness, results=[],
                          elapsed_seconds=time.monotonic()-start)
            with gzip.open(OUT / "candidates" / f"assignment-{candidate_count:06d}.json.gz", "wt") as file:
                json.dump(assignment, file, separators=(",", ":"))
            new_clauses = 0
            results = []
            for q in range(4):
                result = oracle.check(q, true, conflict_budget=args.oracle_conflicts)
                statuses[result["status"]] += 1
                results.append(result)
                if result["status"] != "UNSAT":
                    continue
                assert result["independent_replay"]["status"] == "UNSAT"
                core = result["core"]
                new_clauses += insert(dict(kind="exact-arbitrary-hole-quadrant-core", candidate=candidate_count,
                                           quadrant=q, core=core, clause=result["learned_clause"],
                                           oracle_cnf_sha256=result["cnf_sha256"],
                                           independent_replay=result["independent_replay"]))
                lifted = lifter.lift(core, true)
                new_clauses += insert(dict(kind="geometry-resolution-lift", candidate=candidate_count,
                                           quadrant=q, clause=lifted["lifted_clause"], lifting=lifted))
                compressed = compress_hole_context(model, q, lifted["lifted_clause"], true)
                if compressed:
                    new_clauses += insert(dict(candidate=candidate_count, **compressed))
            parents.flush()
            for result in results:
                row = dict(result)
                if "assumptions" in row:
                    row["assumptions_sha256"] = sha256(json.dumps(row.pop("assumptions"), separators=(",", ":")).encode()).hexdigest()
                record["results"].append(row)
            record["new_clauses"] = new_clauses
            save(OUT / "candidates" / f"candidate-{candidate_count:06d}.json", record)
            if all(row["status"] == "SAT" for row in results):
                packing = oracle.compose(true, results, expected_holes=15)
                assert packing["tile_count"] == 242
                save(SMALL / "full-242-packing.json", packing)
                outcome = "VERIFIED_242_PACKING_FINITE_CASE"
                break
            if new_clauses == 0:
                # Never forbid a candidate merely because an oracle timed out.
                save(SMALL / "unresolved-oracle-candidate.json", record)
                outcome = "UNKNOWN_ORACLE_CANDIDATE"
                break
            if candidate_count == 1 or candidate_count % 10 == 0:
                print(json.dumps(dict(candidate=candidate_count, budgets=[r["hole_count"] for r in witness["quadrants"]],
                                      cross_holes=len(witness["cross_holes"]), new_clauses=new_clauses,
                                      total_clauses=len(added), elapsed_seconds=time.monotonic()-start,
                                      oracle_statuses=dict(statuses))), flush=True)
        result = dict(metadata, finished_utc=datetime.now(timezone.utc).isoformat(),
                      elapsed_seconds=time.monotonic()-start, status=outcome, candidate_count=candidate_count,
                      added_clauses=len(added), parent_records=parent_count, oracle_statuses=dict(statuses),
                      master_limited_calls=limited_calls, master_stats=master.accum_stats(),
                      master_cpu_seconds=master.time_accum(), proof_certificate_available=False,
                      whole_root_solved=False, upstream_merged=False)
    result["parent_log_sha256"] = sha256((OUT / "parents.jsonl").read_bytes()).hexdigest()
    save(SMALL / "result.json", result)
    print(json.dumps({k:v for k,v in result.items() if k not in ("prior_seed_files", "symmetry")}, indent=2), flush=True)


if __name__ == "__main__":
    main()
