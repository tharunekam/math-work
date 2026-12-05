"""Exact Walsh-energy and row-prediction checks on square-free cube graphs."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

from unit_flip import cube_edges, from_mask, square_free


def walsh(values):
    """Unnormalized Walsh transform in binary coordinate order."""
    coefficients = values.copy()
    width = 1
    while width < len(coefficients):
        for start in range(0, len(coefficients), 2 * width):
            for left in range(start, start + width):
                right = left + width
                a, b = coefficients[left], coefficients[right]
                coefficients[left], coefficients[right] = a + b, a - b
        width *= 2
    return coefficients


def row_statistics(values, dimension):
    size = len(values)
    degree = dimension - 1
    count = sum(values)
    frequencies = walsh(values)
    energy_numerator = sum(4 * s.bit_count() * (degree - s.bit_count()) * value**2
                           for s, value in enumerate(frequencies))
    energy = Fraction(energy_numerator, degree**2 * size**2)
    assert sum(value**2 for value in frequencies) == size * count

    scores = [sum(values[v ^ (1 << j)] for j in range(degree)) for v in range(size)]
    variance = Fraction(count, size) - Fraction(sum(t*t for t in scores), size * degree**2)
    assert energy == variance
    # Optimal binary prediction has 'count' ones on the sites with highest score.
    common = sum(sorted(scores, reverse=True)[:count])
    optimal_error = Fraction(2 * (degree * count - common), size * degree)
    assert energy <= optimal_error <= 2 * energy

    parity_rows = [[(v.bit_count() % 2) ^ sign for v in range(size)] for sign in range(2)]
    exact = count in (0, size) or values in parity_rows
    assert (energy == 0) == (optimal_error == 0) == exact
    return energy, optimal_error, count


def audit_graph(n, graph):
    assert square_free(n, graph)
    size = 1 << (n-1)
    edges = cube_edges(n)
    sums = [Fraction(0), Fraction(0)]
    full = rows = 0
    holes = False
    for i in range(n):
        # Removing constant bit i preserves the increasing order of site labels.
        values = [int(e in graph) for e in edges[i*size:(i+1)*size]]
        energy, error, count = row_statistics(values, n)
        sums[0] += energy
        sums[1] += error
        full += count == size
        holes |= count == 0
        rows += count
    rho = Fraction(rows, n*size)
    for r in range(n+1):
        lhs = 2 * r * n * (2*rho-1)
        assert lhs <= r*(r+1) + (n-1)*sums[1]
        assert lhs <= r*(r+1) + 2*(n-1)*sums[0]
    if not sums[0]:
        assert full <= 1 and 2*rows <= (n+1)*size
        assert (2*rows == (n+1)*size) == (full == 1 and not holes)
    return rho, sums[0]/n, sums[1]/n


def main():
    three = Counter()
    for mask in range(1 << 12):
        graph = from_mask(3, mask)
        if not square_free(3, graph):
            continue
        rho, energy, _ = audit_graph(3, graph)
        three['square_free'] += 1
        three['zero_error'] += energy == 0
        three['zero_error_sharp'] += energy == 0 and rho == Fraction(2, 3)
    assert three['square_free'] == 2902
    print('Q3', dict(three))

    catalog = json.loads(Path(__file__).with_name('q7_orbit_masks.json').read_text())
    masks = catalog['canonical']
    assert len(set(masks)) == len(masks) == 180
    num_edges = len(cube_edges(7))
    energies, errors = [], []
    for entry in masks:
        # Catalogue writes its first indexed edge as the most significant bit.
        bits = format(int(entry, 16), f'0{num_edges}b')
        graph = from_mask(7, int(bits[::-1], 2))
        assert len(graph) == 304
        _, energy, error = audit_graph(7, graph)
        energies.append(energy)
        errors.append(error)
    print('Q7 catalogued graphs:', len(masks))
    print('mean transverse Walsh defect:', min(energies), 'to', max(energies))
    print('minimum mean row prediction error:', min(errors), 'to', max(errors))
    for n in range(2, 10):
        graph = {e for e in cube_edges(n) if e[1] - e[0] == 1 or e[0].bit_count() % 2 == 0}
        assert audit_graph(n, graph) == (Fraction(n + 1, 2*n), 0, 0)
    print('sharp parity families checked: Q2 through Q9')


if __name__ == '__main__':
    main()
