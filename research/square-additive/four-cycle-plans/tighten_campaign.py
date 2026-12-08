"""Improve weighted plans and attach rational lower-bound certificates for every table."""
import argparse
import json
from functools import reduce
from math import gcd
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_array, vstack

from plan_campaign import local_maps, obstruction_options, validate_selection

DEN = 4096


def minimal_local_schedules(options):
    valid = [all(mask & eligible for eligible in options) for mask in range(1 << 15)]
    return [mask for mask, yes in enumerate(valid) if yes and all(
        not valid[mask ^ (1 << i)] for i in range(15) if mask >> i & 1)]


class Formulation:
    def __init__(self, schedules, maps):
        self.schedules = schedules
        self.maps = maps
        width = len(schedules)
        n = 45 + 6 * width
        r, c, v = [], [], []
        eq_row, eq_col = [], []
        self.positions = [[] for _ in range(45)]
        for node, js in enumerate(maps):
            for pos in range(width):
                eq_row.append(node)
                eq_col.append(45 + node * width + pos)
            for i, j in enumerate(js):
                row = 15 * node + i
                self.positions[j].append((node, i))
                r.append(row); c.append(j); v.append(-1.)
                for pos, mask in enumerate(schedules):
                    if mask >> i & 1:
                        r.append(row); c.append(45 + node * width + pos); v.append(1.)
        self.eq = coo_array((np.ones(len(eq_row)), (eq_row, eq_col)), shape=(6, n)).tocsc()
        self.ineq = coo_array((np.asarray(v), (r, c)), shape=(90, n)).tocsc()
        matrix = vstack((self.eq, self.ineq), format='csc')
        self.mip = LinearConstraint(matrix, np.r_[np.ones(6), np.full(90, -np.inf)],
                                    np.r_[np.ones(6), np.zeros(90)])
        self.integer = np.r_[np.ones(45), np.zeros(n - 45)]

    def certificate_bound(self, weights, shares):
        local_values = [[0] * 15 for _ in self.maps]
        for j, share in enumerate(shares):
            first, second = self.positions[j]
            local_values[first[0]][first[1]] = share
            local_values[second[0]][second[1]] = DEN * weights[j] - share
        lower_num = 0
        for values in local_values:
            lower_num += min(sum(v for i, v in enumerate(values) if mask >> i & 1)
                             for mask in self.schedules)
        unit = reduce(gcd, weights)
        return unit * ((lower_num + DEN * unit - 1) // (DEN * unit))

    def optimize(self, weights, incumbent, full, k, seconds):
        scale = min(weights)
        objective = np.r_[np.array(weights, dtype=float) / scale,
                          np.zeros(self.integer.size - 45)]
        lp = linprog(objective, A_ub=self.ineq, b_ub=np.zeros(90),
                     A_eq=self.eq, b_eq=np.ones(6), bounds=(0, None), method='highs')
        assert lp.success
        shares = []
        for j, ((node, i), _) in enumerate(self.positions):
            value = -lp.ineqlin.marginals[15 * node + i] * scale
            shares.append(min(DEN * weights[j], max(0, round(DEN * value))))
        lower = self.certificate_bound(weights, shares)
        selected = set(incumbent)

        def improve(x):
            nonlocal selected
            if x is None:
                return
            proposed = {j for j in range(45) if x[j] > 0.5}
            try:
                validate_selection(proposed, self.maps, full, k)
            except AssertionError:
                return
            if (sum(weights[j] for j in proposed), sorted(proposed)) < (
                    sum(weights[j] for j in selected), sorted(selected)):
                selected = proposed

        improve(lp.x)
        used_mip = lower != sum(weights[j] for j in selected)
        if used_mip:
            result = milp(objective, integrality=self.integer, bounds=Bounds(0, 1),
                          constraints=self.mip, options={'time_limit':seconds, 'mip_rel_gap':0})
            improve(result.x)
        upper = sum(weights[j] for j in selected)
        assert lower <= upper
        return sorted(selected, key=lambda j: (weights[j], j)), upper, lower, shares


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--input', type=Path, required=True)
    cli.add_argument('--output', type=Path, required=True)
    cli.add_argument('--seconds', type=float, default=3)
    args = cli.parse_args()
    base = json.loads(args.input.read_text())
    maps, (full, _) = local_maps(), obstruction_options()
    models = {k: Formulation(minimal_local_schedules(full[k]), maps) for k in (5, 6, 7)}
    base['share_denominator'] = DEN
    for table in base['tables']:
        widths = table['cost_and_max_product_bits']
        weights = [w for w, _ in widths]
        for k, model in models.items():
            p = table['plans'][str(k)]
            chosen, cost, lower, shares = model.optimize(weights, p['indices'], full, k, args.seconds)
            masks = validate_selection(set(chosen), maps, full, k)
            available = {j for j, (_, bits) in enumerate(widths) if bits <= 61}
            executable = []
            for omitted, local in enumerate(maps):
                mask = sum(1 << i for i, j in enumerate(local) if j in available)
                if all(mask & choice for choice in full[k]):
                    executable.append(omitted)
            p.update(indices=chosen, unsigned_ratios=cost, lower_bound=lower,
                     first_node_cost_share_numerators=shares, masks_by_omitted_column=masks,
                     fit_61bit_indices=[j for j in chosen if j in available],
                     native_feasible_omitted_columns=executable)
    for k in ('5', '6', '7'):
        sorted_tables = sorted(base['tables'], key=lambda t: (t['plans'][k]['unsigned_ratios'], t['table']))
        base['summary'][k] = {
            'selected':sum(len(t['plans'][k]['indices']) for t in sorted_tables),
            'unsigned_ratios':sum(t['plans'][k]['unsigned_ratios'] for t in sorted_tables),
            'certified_lower_bound':sum(t['plans'][k]['lower_bound'] for t in sorted_tables),
            'proved_optimal_tables':sum(t['plans'][k]['unsigned_ratios'] == t['plans'][k]['lower_bound']
                                        for t in sorted_tables),
            'fit_61bit_ratios':sum(t['cost_and_max_product_bits'][j][0] for t in sorted_tables
                                   for j in t['plans'][k]['fit_61bit_indices']),
            'tables_ascending_cost':[t['table'] for t in sorted_tables]}
    args.output.write_text(json.dumps(base, separators=(',', ':')) + '\n')
    print({k: {a:v for a,v in d.items() if a != 'tables_ascending_cost'}
           for k,d in base['summary'].items()})


if __name__ == '__main__':
    main()
