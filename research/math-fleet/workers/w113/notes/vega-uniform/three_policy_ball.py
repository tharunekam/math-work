"""Certify the full L1 ball of radius 1/13 about equal weights, by direct edge sums."""
from fractions import Fraction
from itertools import product
import json
from uniform_vega import adjacent


FULL_AND_PIVOT = (
    ((0, 1, 6, 7, 9, 10), 11),
    ((2, 3, 4, 5, 8, 11), 12),
    ((3, 4, 5, 7, 9, 12), 0),
)


def certify(policies):
    vertices = range(13)
    shifts = list(product(vertices, repeat=2))
    edges = [(i,j) for i,j in product(vertices, repeat=2) if adjacent(2,i,j)]
    assert len(edges) == 56
    capacities = [[2 + int(p == i) - int(p == j) for p in vertices] for i,j in shifts]
    average = [[0] * len(shifts) for _ in shifts]
    individual = []
    for full,pivot in policies:
        assert len(full) == len(set(full)) == 6 and pivot not in full
        selected = []
        for w in capacities:
            v = [w[i] if i in full else 0 for i in vertices]
            v[pivot] = 13 - sum(v)
            assert all(0 <= x <= y for x,y in zip(v,w)) and sum(v) == 13
            selected.append(v)
        largest = 0
        for a,u in enumerate(selected):
            deg = [sum(u[i] for i,k in edges if k == j) for j in vertices]
            for b,v in enumerate(selected):
                mixed = sum(x*y for x,y in zip(deg,v))
                largest = max(mixed,largest)
                average[a][b] += mixed
        individual.append(largest)
    assert all(row[b] == average[b][a] for a,row in enumerate(average) for b in range(len(shifts)))
    maximal = max(max(row) for row in average)
    minimum = min(min(row) for row in average)
    maxima = [(shifts[a],shifts[b]) for a,row in enumerate(average) for b,s in enumerate(row)
              if s == maximal]
    bound = Fraction(maximal, len(policies)*2*26**2)
    assert bound < Fraction(1,50)
    return {'radius_l1':'1/13', 'capacity_units':26, 'ordered_edges':len(edges),
            'vertex_shifts':len(shifts), 'distinct_shifted_vectors':len(set(map(tuple,capacities))),
            'policies':[{'full':list(f),'pivot':p} for f,p in policies],
            'affine_feasible_checks':len(shifts)*len(policies),
            'all_ordered_generator_pairs':len(shifts)**2, 'individual_max_mixed':individual,
            'sum_mixed_min':minimum, 'sum_mixed_max':maximal, 'sum_mixed_max_pairs':len(maxima),
            'first_maximizer':maxima[0], 'unordered_energy_bound':str(bound),
            'gap_to_one_fiftieth':str(Fraction(1,50)-bound)}

def solve():
    result = certify(FULL_AND_PIVOT)
    assert (result['sum_mixed_min'],result['sum_mixed_max']) == (60,79)
    return result


if __name__ == '__main__':
    print(json.dumps(solve(),indent=2))
