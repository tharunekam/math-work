"""Exact periodic finite blockers for affine copies in a prescribed slope window.

The circle has circumference one. A cell j means the CLOSED arc between j/Q
and (j+1)/Q, read modulo one. All arithmetic used for the certificate is exact.
"""
from collections import Counter
from fractions import Fraction
from math import floor


def offsets(points, slope, grid_size):
    return {floor(grid_size * slope * x) % grid_size for x in points}


def cover_translates(points, slopes, grid_size):
    """Greedily hit every discrete translate at each specified slope."""
    if not points or not slopes or grid_size < 1:
        raise ValueError("nonempty points, slopes and a positive grid size required")
    offsets_by_slope = [offsets(points, slope, grid_size) for slope in slopes]
    missed = {(j, b) for j in range(len(slopes)) for b in range(grid_size)}
    chosen = set()
    while missed:
        scores = Counter((b + offset) % grid_size
                         for j, b in missed for offset in offsets_by_slope[j])
        cell = min(scores, key=lambda candidate: (-scores[candidate], candidate))
        chosen.add(cell)
        missed = {(j, b) for j, b in missed
                  if (cell - b) % grid_size not in offsets_by_slope[j]}
    return chosen


def robust_cells(chosen, grid_size, slope_error_cells):
    """Allow one cell for adding fractional parts, plus the slope perturbation."""
    if slope_error_cells < 0:
        raise ValueError("negative cell tolerance")
    return {(j + delta) % grid_size for j in chosen
            for delta in range(-slope_error_cells, slope_error_cells + 2)}


def verify_interval(points, cells, grid_size, left, right):
    """Prove coverage on the WHOLE rational interval by checking its breakpoints.

    The offset of a point is constant between adjacent breakpoints. Breakpoints
    themselves are tested separately. Requiring BOTH consecutive cells for a
    given hit proves coverage for every real translation, including boundaries.
    """
    if not points or grid_size < 1 or right < left:
        raise ValueError("invalid interval instance")
    breaks = {left, right}
    for x in points:
        if x:
            lo, hi = sorted((grid_size * x * left, grid_size * x * right))
            for n in range(floor(lo), floor(hi) + 1):
                s = Fraction(n, grid_size * x)
                if left < s < right:
                    breaks.add(s)
    breaks = sorted(breaks)
    probes = list(breaks) + [(s+t)/2 for s,t in zip(breaks, breaks[1:])]
    for s in probes:
        shifts = offsets(points, s, grid_size)
        for b in range(grid_size):
            if not any((b+d) % grid_size in cells and (b+d+1) % grid_size in cells
                       for d in shifts):
                return False, {"slope": str(s), "translate_cell": b}
    return True, {"slope_breakpoints": len(breaks),
                  "slope_states_tested": len(probes),
                  "translate_cells_per_state": grid_size}


if __name__ == "__main__":
    import json
    # Dyadic-rational coordinates from 2^(-2^n), with n=0,...,3.
    points = [Fraction(1, 2**(2**n)) for n in range(4)]
    Q = 257
    slopes = [Fraction(1)]
    seeds = cover_translates(points, slopes, Q)
    cells = robust_cells(seeds, Q, 1)
    interval = (Fraction(1) - Fraction(2,Q), Fraction(1) + Fraction(2,Q))
    accepted, details = verify_interval(points, cells, Q, *interval)
    if not accepted:
        raise RuntimeError(details)
    print(json.dumps({"circumference": 1, "cells": Q, "sequence": "2^(-2^n), 0 <= n < 4",
                      "certified_slope_interval": list(map(str, interval)),
                      "integer_transversal_size": len(seeds),
                      "hole_cells": sorted(cells),
                      "hole_length": str(Fraction(len(cells), Q)),
                      "verified": accepted, **details}, indent=2))
