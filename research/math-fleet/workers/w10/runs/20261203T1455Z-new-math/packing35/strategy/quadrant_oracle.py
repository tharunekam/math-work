"""Exact quadrant extension oracle for the C3333X3 interface decomposition.

The shared Boolean IDs are those of interface_model.build().  Every private
variable is allocated above that model's maximum ID.  An UNSAT assumption core
gives a necessary interface clause, not a proof certificate by itself.  Imports
start no SAT search.  The complete packing statement is not asserted here.
"""
from __future__ import annotations

from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
from pysat.solvers import Solver

import interface_model as interface
import signed_model as m

ROOT = Path(__file__).resolve().parent


def cnf_hash(variables, clauses):
    h = sha256(f"p cnf {variables} {len(clauses)}\n".encode())
    for clause in clauses:
        h.update((" ".join(map(str, clause)) + " 0\n").encode())
    return h.hexdigest()


class QuadrantOracle:
    """Four independent exact-cover solvers with shared interface variables.

    check(q, true_global_vars, conflict_budget) treats membership in the supplied
    positive-variable set as the complete assignment to the relevant interface
    tile variables.  Exactly one q-pattern flag must also be present.  Callers
    must obtain this set from a checked interface model, or explicitly construct
    a projected local-control assignment as done by the controls below.
    """

    def __init__(self, model=None, solver_name="cadical300"):
        self.model = interface.build() if model is None else model
        self.solver_name = solver_name
        self.parts = [self._build(q) for q in range(4)]
        self.solvers = [Solver(name=solver_name, bootstrap_with=p["clauses"],
                               use_timer=True) for p in self.parts]

    def _build(self, q):
        quad = m.QUADS[q]
        shared = [(v, t) for v, t in enumerate(self.model["tiles"], 1)
                  if m.baseline.cells(t) & quad]
        internal = [t for t in m.baseline.PYRAMIDS if m.baseline.cells(t) <= quad]
        assert len(internal) == 900
        # Independently check that no physical placement meeting this quadrant
        # has been lost between the cross and the internal-placement classes.
        all_meeting = {t for t in m.baseline.PYRAMIDS if m.baseline.cells(t) & quad}
        assert all_meeting == {t for _, t in shared} | set(internal)
        assert not ({t for _, t in shared} & set(internal))
        n = self.model["variables"]
        internal_vars = {}
        by = defaultdict(list)
        for v, t in shared:
            for p in m.baseline.cells(t) & quad:
                by[p].append(v)
        for tile in internal:
            n += 1
            internal_vars[n] = tile
            for p in m.baseline.cells(tile):
                by[p].append(n)
        holes = {}
        for p in sorted(quad):
            n += 1
            holes[p] = n
        clauses = []
        for p in sorted(quad):
            ids = by[p] + [holes[p]]
            clauses.append(ids)
            clauses.extend([-a, -b] for a, b in combinations(ids, 2))

        rows = self.model["flags"][q]
        fs = [row["flag"] for row in rows]
        assert len(fs) == 658 and len(set(fs)) == 658
        clauses.append(fs)
        # A sequential at-most-one encoding, together with the previous OR.
        previous = None
        for i, flag in enumerate(fs):
            if i < len(fs) - 1:
                n += 1
                current = n
                clauses.append([-flag, current])
                if previous is not None:
                    clauses.append([-previous, current])
            else:
                current = None
            if previous is not None:
                clauses.append([-flag, -previous])
            previous = current

        supporting_flags = defaultdict(list)
        for row in rows:
            for point in row["holes"]:
                p = tuple(point)
                assert p in quad
                supporting_flags[p].append(row["flag"])
                clauses.append([-row["flag"], holes[p]])
        for p in sorted(quad):
            clauses.append([-holes[p]] + supporting_flags[p])
        return dict(quadrant=q, variables=n, clauses=clauses,
                    interface_ids=[v for v, _ in shared],
                    internal_vars=internal_vars, holes=holes,
                    pattern_by_flag={r["flag"]: r for r in rows},
                    cnf_sha256=cnf_hash(n, clauses))

    def manifest(self):
        return dict(
            shared_interface_cnf_sha256=cnf_hash(self.model["variables"], self.model["clauses"]),
            solver=self.solver_name,
            source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
            quadrants=[dict(quadrant=p["quadrant"], variables=p["variables"],
                            clauses=len(p["clauses"]), internal_placements=len(p["internal_vars"]),
                            interface_placements=len(p["interface_ids"]), cnf_sha256=p["cnf_sha256"])
                       for p in self.parts],
            scope="Exact interior extension for fixed C3333X3 interface tiles and the selected three-hole pattern. An UNSAT core is a search result until separately certified.")

    def assumptions(self, q, true_global_vars):
        part = self.parts[q]
        selected = set(true_global_vars) & set(part["pattern_by_flag"])
        assert len(selected) == 1, "Exactly one quadrant pattern flag is required"
        return [next(iter(selected))] + [v if v in true_global_vars else -v
                                       for v in part["interface_ids"]]

    def check(self, q, true_global_vars, conflict_budget=10000):
        part, solver = self.parts[q], self.solvers[q]
        assumptions = self.assumptions(q, true_global_vars)
        started = time.monotonic()
        solver.conf_budget(conflict_budget)
        verdict = solver.solve_limited(assumptions=assumptions)
        out = dict(quadrant=q, status={True: "SAT", False: "UNSAT", None: "UNKNOWN"}[verdict],
                   seconds=time.monotonic() - started, cnf_sha256=part["cnf_sha256"],
                   assumptions=assumptions, conflict_budget=conflict_budget,
                   solver_accum_stats=solver.accum_stats(), proof_certificate_available=False)
        if verdict is False:
            core = solver.get_core()
            assert core is not None and set(core) <= set(assumptions)
            assert len(set(core)) == len(core)
            clause = [-lit for lit in core]
            assert all((lit > 0) != (abs(lit) in true_global_vars) for lit in clause)
            out.update(core=core, learned_clause=clause)
        elif verdict is True:
            sat = {lit for lit in solver.get_model() if lit > 0}
            assert all(any((v > 0) == (abs(v) in sat) for v in c) for c in part["clauses"])
            assert all((v > 0) == (abs(v) in sat) for v in assumptions)
            chosen = [tile for v, tile in part["internal_vars"].items() if v in sat]
            selected_interfaces = [self.model["tiles"][v - 1] for v in part["interface_ids"]
                                   if v in true_global_vars]
            hole_set = {p for p, v in part["holes"].items() if v in sat}
            selected_flag = next(v for v in part["pattern_by_flag"] if v in true_global_vars)
            assert hole_set == set(map(tuple, part["pattern_by_flag"][selected_flag]["holes"]))
            used = set()
            for tile in selected_interfaces + chosen:
                cells = m.baseline.cells(tile)
                # The interface CNF checks full-footprint mutual disjointness.
                # For this oracle's geometric conclusion, exact cover in q is
                # sufficient; private tiles cannot escape q.
                assert used.isdisjoint(cells & m.QUADS[q])
                used |= cells & m.QUADS[q]
            assert used == m.QUADS[q] - hole_set
            assert all(m.baseline.cells(t) <= m.QUADS[q] for t in chosen)
            out.update(interior_tiles=chosen, holes=sorted(hole_set), verified_exact_quadrant=True)
        return out

    def independent_core_check(self, q, core):
        """Replay an extracted assumption core with a fresh MiniSat solver."""
        part = self.parts[q]
        allowed = set(part["interface_ids"]) | set(part["pattern_by_flag"])
        assert all(abs(v) in allowed for v in core)
        started = time.monotonic()
        with Solver(name="minisat22", bootstrap_with=part["clauses"]) as check:
            verdict = check.solve(assumptions=core)
        return dict(solver="minisat22", status="UNSAT" if verdict is False else "SAT",
                    seconds=time.monotonic() - started, checked_core=core,
                    cnf_sha256=part["cnf_sha256"], formal_proof_certificate_available=False)

    def close(self):
        for solver in self.solvers:
            solver.delete()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


def controls():
    model = interface.build()
    by_footprint = {frozenset(m.baseline.cells(t)): t for t in m.baseline.PYRAMIDS}
    interface_ids = {t: v for v, t in enumerate(model["tiles"], 1)}
    source_controls = json.loads((m.SOURCE / "local-controls.json").read_text())
    records = []
    with QuadrantOracle(model) as oracle:
        # Four reflected positive controls from the source's complete table.
        # Convert its signed-arm convention by footprint, avoiding any implicit
        # agreement with our bounding-box tuple convention.
        for q, index in enumerate((0, 546, 63, 359)):
            codes, raw_tiles = source_controls[index]
            assert len(codes) == 3
            flag = next(r["flag"] for r in model["flags"][q] if r["catalog_index"] == index)
            reflected = []
            used = set()
            # The source uses (x, y, horizontal_sign, vertical_sign).
            # Convert to (row=y, column=x) before applying board reflections.
            for c, r, dc, dr in raw_tiles:
                points = {(r + k * dr, c) for k in range(3)} | {(r, c + k * dc) for k in range(3)}
                points = {(34 - r if q >= 2 else r, 34 - c if q % 2 else c) for r, c in points}
                tile = by_footprint[frozenset(points)]
                assert used.isdisjoint(points)
                used |= points
                reflected.append(tile)
            holes = {m.local(q, code) for code in codes}
            assert m.QUADS[q] - used == holes
            true_vars = {flag} | {interface_ids[t] for t in reflected if t in interface_ids}
            result = oracle.check(q, true_vars, conflict_budget=100000)
            assert result["status"] == "SAT", result
            records.append(dict(kind="published_local_positive", catalog_index=index, **result))

        # The relaxed interface's four non-tileable corner regions provide
        # meaningful negative controls.  Check every extracted core afresh.
        witness = json.loads((ROOT / "interface-result.json").read_text())["witness"]
        true_vars = {interface_ids[tuple(t)] for t in witness["tiles"]}
        for row in witness["quadrants"]:
            true_vars.add(next(r["flag"] for r in model["flags"][row["quadrant"]]
                               if r["catalog_index"] == row["catalog_index"]))
        for q in range(4):
            result = oracle.check(q, true_vars, conflict_budget=100000)
            assert result["status"] == "UNSAT", result
            replay = oracle.independent_core_check(q, result["core"])
            assert replay["status"] == "UNSAT"
            records.append(dict(kind="relaxed_interface_negative", independent_core_replay=replay, **result))
        receipt = dict(status="PASS", manifest=oracle.manifest(), controls=records,
                       full_root_accepted=False, lean_kernel_checked=False)
    path = ROOT / "quadrant-oracle-controls.json"
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(dict(status="PASS", positive=4, negative=4,
                          core_lengths=[len(r["core"]) for r in records if "core" in r],
                          receipt=str(path), receipt_sha256=sha256(path.read_bytes()).hexdigest()), indent=2))


if __name__ == "__main__":
    controls()
