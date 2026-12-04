#!/usr/bin/env python3
"""Floating-point sanity checks, deliberately separate from exact diagnostics.

Passing these numerical tests is not a proof of any character-sum bound.
"""
import json
import math
import numpy as np
from verify_singer_polarity_exact import datasets, difference_lookup, blocker_rows


def main():
    tolerance = 1e-7
    source = datasets()
    reports = []
    for q in (16,32):
        D,polynomial = source[q]
        v = q*q+q+1
        n = q+1
        lookup = difference_lookup(D,v)
        requested = range(v) if q == 16 else (0,1,2,3,4,100,500)
        tested = 0
        non_diagonal = 0
        largest_non_diagonal = 0.0
        examples = []
        for outsider in requested:
            if outsider in D:
                continue
            rows = blocker_rows(D,v,lookup,outsider)
            fixed = sum(x == y for x,y,z in rows)
            measure = np.zeros((v,v),dtype=np.float64)
            for x,y,z in rows:
                measure[x,y] += 1.0
            spectrum = np.abs(np.fft.fft2(measure))
            spectrum[0,0] = 0.0
            maximum = float(np.max(spectrum))
            tested += 1
            if fixed == n:
                assert abs(maximum-n) <= tolerance
            else:
                non_diagonal += 1
                largest_non_diagonal = max(largest_non_diagonal,maximum)
                assert maximum <= 4*math.sqrt(q)+tolerance,(q,outsider,maximum)
            if q == 32 or outsider < 5:
                examples.append({
                    'outsider':outsider,'fixed_points':fixed,
                    'max_nonzero_fourier_magnitude':maximum,
                    'applicable_bound':n if fixed == n else 4*math.sqrt(q),
                    'case':'diagonal exception' if fixed == n else 'nonidentity polarity',
                })
        reports.append({
            'q':q,'v':v,'outsiders_tested':tested,
            'non_diagonal_outsiders_tested':non_diagonal,
            'frequency_pairs_per_outsider':v*v,
            'largest_non_diagonal_magnitude':largest_non_diagonal,
            'non_diagonal_bound':4*math.sqrt(q),
            'examples':examples,
        })
    print(json.dumps({
        'status':'NUMERICAL_SANITY_CHECK_PASS',
        'numpy_version':np.__version__,
        'input_dtype':'float64','fft_output_dtype':'complex128',
        'absolute_tolerance':tolerance,
        'scope':'Every frequency pair for every q=16 outsider; every frequency pair for four selected q=32 outsiders.',
        'warning':'Floating-point diagnostics only. This output proves no exact Fourier inequality or asymptotic theorem.',
        'reports':reports,
    },indent=2))


if __name__ == '__main__':
    main()
