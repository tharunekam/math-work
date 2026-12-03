"""Exact quadrant extension with explicit hole variables and arbitrary budgets.

Only geometry is encoded in each subsolver.  Every core clause is therefore
necessary for any physical full-board packing, without a three-hole-pattern
guard.  This module performs no search on import.  Solver UNSAT reports still
require a proof certificate before they can support a formal root theorem.
"""
from __future__ import annotations

from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
from pysat.solvers import Solver
import signed_model as m


def cnf_hash(variables, clauses):
    h = sha256(f"p cnf {variables} {len(clauses)}\n".encode())
    for clause in clauses:
        h.update((" ".join(map(str, clause)) + " 0\n").encode())
    return h.hexdigest()


class GeneralQuadrantOracle:
    """Persistent exact-cover solvers with interface tiles and actual holes.

    The parent must supply a complete assignment to the semantic shared
    variables: membership in true_global_vars gives each tile/hole value.
    Every private variable is above the master's declared maximum.
    """

    def __init__(self, model, solver_name="cadical300", verification_solver="minisat22"):
        self.model = model
        assert set(model["holes"]) == m.BOARD
        assert len(set(model["holes"].values())) == 1225
        assert max(model["holes"].values()) <= model["variables"]
        self.solver_name = solver_name
        self.verification_solver = verification_solver
        self.parts = [self._build(q) for q in range(4)]
        self.solvers = [Solver(name=solver_name, bootstrap_with=p["clauses"], use_timer=True)
                        for p in self.parts]
        self.checkers = [Solver(name=verification_solver, bootstrap_with=p["clauses"], use_timer=True)
                         for p in self.parts]

    def _build(self, q):
        quad = m.QUADS[q]
        shared = [(v, t) for v, t in enumerate(self.model["tiles"], 1)
                  if m.baseline.cells(t) & quad]
        internal = [t for t in m.baseline.PYRAMIDS if m.baseline.cells(t) <= quad]
        assert len(shared) == 252 and len(internal) == 900
        all_meeting = {t for t in m.baseline.PYRAMIDS if m.baseline.cells(t) & quad}
        assert all_meeting == {t for _, t in shared} | set(internal)
        assert not ({t for _, t in shared} & set(internal))
        by = defaultdict(list)
        for v, tile in shared:
            for p in m.baseline.cells(tile) & quad:
                by[p].append(v)
        n = self.model["variables"]
        private = {}
        for tile in internal:
            n += 1
            private[n] = tile
            for p in m.baseline.cells(tile):
                by[p].append(n)
        clauses = []
        for p in sorted(quad):
            ids = by[p] + [self.model["holes"][p]]
            clauses.append(ids)
            clauses.extend([-a, -b] for a, b in combinations(ids, 2))
        shared_ids = [v for v, _ in shared]
        hole_ids = [self.model["holes"][p] for p in sorted(quad)]
        assert set(shared_ids).isdisjoint(hole_ids)
        return dict(quadrant=q, variables=n, clauses=clauses,
                    interface_ids=shared_ids, hole_ids=hole_ids,
                    internal_vars=private, cnf_sha256=cnf_hash(n, clauses))

    def assumptions(self, q, true_global_vars):
        part = self.parts[q]
        # The truth of every hole is fixed explicitly. No hidden pattern flag,
        # hole cap, or other quadrant's assumptions enter this exact subproblem.
        variables = part["interface_ids"] + part["hole_ids"]
        return [v if v in true_global_vars else -v for v in variables]

    def manifest(self):
        return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                    master_cnf_sha256=cnf_hash(self.model["variables"], self.model["clauses"]),
                    solver=self.solver_name, verification_solver=self.verification_solver,
                    quadrants=[dict(quadrant=p["quadrant"], variables=p["variables"],
                                    clauses=len(p["clauses"]), shared_tile_variables=len(p["interface_ids"]),
                                    shared_hole_variables=len(p["hole_ids"]),
                                    private_placements=len(p["internal_vars"]), cnf_sha256=p["cnf_sha256"])
                               for p in self.parts],
                    scope="Exact quadrant geometry with arbitrary explicit hole sets. Cores contain only shared tile/hole literals. No kernel UNSAT certificate is supplied.")

    def check_core(self, q, core, conflict_budget=10000):
        """Independent, bounded replay; an UNKNOWN result never justifies a cut."""
        part, checker = self.parts[q], self.checkers[q]
        assert len(core) == len(set(core))
        allowed = set(part["interface_ids"] + part["hole_ids"])
        assert all(abs(v) in allowed for v in core)
        started = time.monotonic()
        checker.conf_budget(conflict_budget)
        verdict = checker.solve_limited(assumptions=core)
        out = dict(status={True: "SAT", False: "UNSAT", None: "UNKNOWN"}[verdict],
                   seconds=time.monotonic() - started, solver=self.verification_solver,
                   conflict_budget=conflict_budget, assumptions=core,
                   cnf_sha256=part["cnf_sha256"], proof_certificate_available=False)
        if verdict is False:
            reduced = checker.get_core()
            assert reduced is not None and set(reduced) <= set(core)
            out["core"] = reduced
        return out

    def check(self, q, true_global_vars, conflict_budget=10000, verify_core=True):
        part, solver = self.parts[q], self.solvers[q]
        assumptions = self.assumptions(q, true_global_vars)
        started = time.monotonic()
        solver.conf_budget(conflict_budget)
        verdict = solver.solve_limited(assumptions=assumptions)
        out = dict(quadrant=q, status={True: "SAT", False: "UNSAT", None: "UNKNOWN"}[verdict],
                   seconds=time.monotonic() - started, cnf_sha256=part["cnf_sha256"],
                   conflict_budget=conflict_budget, solver_accum_stats=solver.accum_stats(),
                   proof_certificate_available=False)
        if verdict is False:
            core = solver.get_core()
            assert core is not None and set(core) <= set(assumptions)
            assert len(set(core)) == len(core)
            out["core_before_independent_replay"] = core
            if verify_core:
                replay = self.check_core(q, core, conflict_budget=conflict_budget)
                out["independent_replay"] = replay
                if replay["status"] == "SAT":
                    raise AssertionError("Independent oracle replay contradicted UNSAT")
                if replay["status"] == "UNKNOWN":
                    out["status"] = "UNKNOWN_CORE_REPLAY"
                    return out
                core = replay["core"]
            clause = [-lit for lit in core]
            assert all((lit > 0) != (abs(lit) in true_global_vars) for lit in clause)
            out.update(core=core, learned_clause=clause, assumptions=assumptions)
        elif verdict is True:
            sat = {lit for lit in solver.get_model() if lit > 0}
            assert all(any((v > 0) == (abs(v) in sat) for v in c) for c in part["clauses"])
            assert all((v > 0) == (abs(v) in sat) for v in assumptions)
            chosen = [tile for v, tile in part["internal_vars"].items() if v in sat]
            shared = [self.model["tiles"][v - 1] for v in part["interface_ids"]
                      if v in true_global_vars]
            holes = {p for p in m.QUADS[q] if self.model["holes"][p] in true_global_vars}
            used = set()
            for tile in shared + chosen:
                points = m.baseline.cells(tile) & m.QUADS[q]
                assert used.isdisjoint(points)
                used |= points
            assert used == m.QUADS[q] - holes
            assert all(m.baseline.cells(t) <= m.QUADS[q] for t in chosen)
            out.update(interior_tiles=chosen, holes=sorted(holes), verified_exact_quadrant=True)
        return out

    def compose(self, true_global_vars, quadrant_results, expected_holes=15):
        """Verify actual geometry after four SAT answers for one master model."""
        assert len(quadrant_results) == 4
        tiles = [tile for v, tile in enumerate(self.model["tiles"], 1) if v in true_global_vars]
        for q, result in enumerate(quadrant_results):
            assert result["quadrant"] == q and result["status"] == "SAT"
            assert set(map(tuple, result["holes"])) == {
                p for p in m.QUADS[q] if self.model["holes"][p] in true_global_vars}
            tiles.extend(map(tuple, result["interior_tiles"]))
        legal = set(m.baseline.PYRAMIDS)
        assert len(set(tiles)) == len(tiles)
        used = set()
        for tile in tiles:
            assert tile in legal
            cells = m.baseline.cells(tile)
            assert len(cells) == 5 and cells <= m.BOARD and used.isdisjoint(cells)
            used |= cells
        holes = m.BOARD - used
        assert holes == {p for p, v in self.model["holes"].items() if v in true_global_vars}
        assert len(holes) == expected_holes
        assert 5 * len(tiles) + len(holes) == 1225
        return dict(verified=True, tile_count=len(tiles), tiles=tiles, holes=sorted(holes),
                    whole_root_solved=False,
                    scope="A physical finite-board packing. An all-n equality is not implied by this witness.")

    def close(self):
        for solver in self.solvers + self.checkers:
            solver.delete()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()
