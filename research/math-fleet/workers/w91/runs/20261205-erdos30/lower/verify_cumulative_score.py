#!/usr/bin/env python3
"""Replay signed cumulative moments exactly and the paired Fourier identity numerically."""
from fractions import Fraction as Q
import hashlib
import json
from math import cos, pi, sin, sqrt
from pathlib import Path
from random import Random

COEFS = (0, 427, 378, 312, 238, 165, 102, 53, 20, 4, 0)
SEED = 20261205


def abs_linear_area(width, left, right):
    if left*right < 0:
        return width*(left*left+right*right)/(2*abs(left-right))
    return width*(abs(left)+abs(right))/2


def signed_cells(marks, M, j):
    k = len(marks)
    s = Q(k, M)
    height = Q(M, k*k)
    events = {Q(0): Q(0), Q(16): Q(0)}

    def put(a, b, value):
        events[a] = events.get(a, Q(0))+value
        events[b] = events.get(b, Q(0))-value

    for h in range(1, j+1):
        for i, base in enumerate(marks):
            center = s*((marks[(i+h) % k]-base) % M)
            put(center-s/2, center+s/2, height)
    put(Q(1, 2), j+Q(1, 2), -1)
    assert min(events) >= 0 and max(events) <= 16
    slope = Q(0)
    cells = []
    edges = sorted(events)
    for x, y in zip(edges, edges[1:]):
        slope += events[x]
        cells.append((x, y, slope))
    return cells


def check(marks, M):
    t = 8*pi/3
    k = len(marks)
    s = k/M
    eta = s/2
    damp = sin(t*eta)/(t*eta)
    errors = []
    bounds = []
    actual = []
    for j in range(1, 10):
        cells = signed_cells(marks, M, j)
        F = moment = area = cost = Q(0)
        for x, y, rho in cells:
            end = F+(y-x)*rho
            moment += (y*y-x*x)*rho/2
            area += (y-x)*(F+end)/2
            cost += abs_linear_area(y-x, F, end)
            F = end
        assert F == moment == area == 0

        def mixed(a):
            return COEFS[a]/t*sum(float(rho)*(sin(t*(float(y)-a))-sin(t*(float(x)-a))) for x, y, rho in cells)

        shift = mixed(j)-mixed(j+1)
        bound = t*sqrt(COEFS[j]**2-2*COEFS[j]*COEFS[j+1]*cos(t)+COEFS[j+1]**2)*float(cost)
        assert abs(shift) <= bound+2e-9
        errors.append(shift)
        bounds.append(bound)
        actual.append(damp*sum(cos(t*(s*((marks[(i+j) % k]-marks[i]) % M)-j)) for i in range(k))/k)
    model = -sqrt(3)/t
    actual_score = 446+2*sum(a*u for a, u in zip(COEFS[1:10], actual))
    model_score = 446+2*sum(COEFS)*model
    assert actual_score >= -2e-9
    assert abs(actual_score-model_score-2*sum(errors)) < 2e-8
    assert actual_score <= model_score+2*sum(bounds)+2e-8


def main():
    rng = Random(SEED)
    rows = 0
    for k in (10, 13, 17, 23):
        for step in (4, 10, 23):
            for _ in range(5):
                # Exactly one chosen mark per stratum keeps all 9-step laws in [0,16].
                marks = [i*step+rng.randrange(step) for i in range(k)]
                check(marks, k*step)
                rows += 1
    print(json.dumps(dict(seed=SEED, cyclic_inputs=rows, signed_cdf_laws=9*rows,
                          scalar_telescope_replays=rows, Fourier_tolerance=2e-8,
                          source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
