"""Decide whether all thirteen available forward radii can occur together."""

import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

from paired_audit import context, eligible, acyclic

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'search/solver-deps'))
from ortools.sat.python import cp_model


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--completion-parity', action='store_true')
    parser.add_argument('--seconds', type=int, default=50)
    args = parser.parse_args()
    ctx = context()
    rows = eligible(ctx)
    component = ctx[-1]
    model = cp_model.CpModel()
    chosen = {row: model.new_bool_var('') for row in rows}
    groups = defaultdict(list)
    ports = defaultdict(list)
    nodes = set(component.values())
    rank = {node: model.new_int_var(0, len(nodes)-1, '') for node in nodes}
    for (u, k, f), edges in rows.items():
        flag = chosen[u, k, f]
        groups[k, f].append(flag)
        for a, b in edges:
            ports['out', a].append(flag)
            ports['in', b].append(flag)
            model.add(rank[component[a]] < rank[component[b]]).only_enforce_if(flag)
    model.add_exactly_one(groups[1, True])
    forward_radii = sorted(k for k, f in groups if f and k != 1)
    reverse_radii = sorted(k for k, f in groups if not f)
    q = len(forward_radii)
    for k in forward_radii:
        model.add_exactly_one(groups[k, True])
    for k in reverse_radii:
        model.add_at_most_one(groups[k, False])
    model.add(sum(flag for (u, k, f), flag in chosen.items() if not f) == q)
    for flags in ports.values():
        model.add_at_most_one(flags)
    if args.completion_parity:
        delta = sum((1 if f else -1)*flag for (u,k,f),flag in chosen.items() if u%2)
        model.add(1-delta == 4*model.new_int_var(-7,7,''))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = args.seconds
    status = solver.solve(model)
    report = {'possible_forward_radii': forward_radii, 'possible_reverse_radii':reverse_radii,
              'q_upper_bound':q, 'completion_parity_enforced':args.completion_parity,
              'status':solver.status_name(status), 'seconds':solver.wall_time}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        selected = sorted(row for row, flag in chosen.items() if solver.value(flag))
        center, = [u for u,k,f in selected if f and k==1]
        optional = [r for r in selected if r!=(center,1,True)]
        assert len(optional) == 2*q and acyclic(ctx[0]+ctx[1]+[e for r in selected for e in rows[r]])
        report.update(center=center, optional_rows=optional, hh_edges=[], score=5*q)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
