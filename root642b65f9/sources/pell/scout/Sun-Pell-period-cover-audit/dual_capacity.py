"""Use candidate LP weights only after verifying an exact integer capacity bound."""
import warnings

import numpy as np
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix


def selected_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def certifier(choices, row_count, unknown_capacity):
    group_count = len(choices)
    variable_count = row_count + group_count + 1
    maximum_weight_column = variable_count - 1
    rows, columns, values = [], [], []
    constraint = 0

    def coefficient(column, value):
        rows.append(constraint)
        columns.append(column)
        values.append(value)

    for index in range(row_count):
        coefficient(index, 1)
        coefficient(maximum_weight_column, -1)
        constraint += 1
    for group, (_, buckets) in enumerate(choices):
        # Treat every single-row class as having at most the maximum row weight.
        coefficient(maximum_weight_column, 1)
        coefficient(row_count + group, -1)
        constraint += 1
        for _, mask in buckets:
            if mask.bit_count() < 2:
                continue
            for index in selected_indices(mask):
                coefficient(index, 1)
            coefficient(row_count + group, -1)
            constraint += 1
    upper_matrix = coo_matrix((values, (rows, columns)), shape=(constraint, variable_count)).tocsr()
    upper_vector = np.zeros(constraint)
    weight_sum = coo_matrix((np.ones(row_count), ([0] * row_count, range(row_count))),
                            shape=(1, variable_count)).tocsr()

    def check(depth, remaining):
        objective = np.array([0.] * (row_count + depth) + [1.] * (group_count - depth)
                             + [float(unknown_capacity)])
        bounds = [(0., None) if (remaining >> index) & 1 else (0., 0.) for index in range(row_count)]
        bounds.extend([(0., None)] * (group_count + 1))
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', OptimizeWarning)
            solution = linprog(objective, A_ub=upper_matrix, b_ub=upper_vector,
                               A_eq=weight_sum, b_eq=[1.], bounds=bounds, method='highs',
                               options={'time_limit': 1.8, 'threads': 1})
        if solution.x is None or solution.fun >= 1 - 1e-7:
            return False
        weights = [max(0, round(float(weight) * 10**8)) if (remaining >> index) & 1 else 0
                   for index, weight in enumerate(solution.x[:row_count])]
        capacity = unknown_capacity * max(weights)
        for _, buckets in choices[depth:]:
            capacity += max(sum(weights[i] for i in selected_indices(mask)) for _, mask in buckets)
        return capacity < sum(weights)

    return check
