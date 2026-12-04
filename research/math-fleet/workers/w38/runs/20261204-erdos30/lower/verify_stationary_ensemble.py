"""Verify the ordered projective-plane model by exact integer enumeration."""
from fractions import Fraction
import json
import numpy as np


def multiply(x, y, q, polynomial):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & q:
            x ^= polynomial
        y >>= 1
    return z


def enumerate_model(s, m, polynomial):
    q = s * s
    v = q*q + q + 1
    product = [[multiply(x, y, q, polynomial) for y in range(q)] for x in range(q)]
    assert all(len(set(row)) == q for row in product[1:])
    def power(x, n):
        y = 1
        for _ in range(n):
            y = product[y][x]
        return y
    subfield = {x for x in range(q) if power(x, s) == x}
    assert len(subfield) == s and all(product[x][y] in subfield for x in subfield for y in subfield)
    cosets = []
    unused = set(range(q))
    while unused:
        a = min(unused)
        coset = sorted(a ^ u for u in subfield)
        cosets.append(coset)
        unused.difference_update(coset)
    assert len(cosets) == s and s % m == 0
    vertices = []
    for xs in cosets:
        for j in range(0, s, m):
            vertices.extend((x, y) for x in xs for ys in cosets[j:j+m] for y in ys)
    label = {point: i for i, point in enumerate(vertices)}
    assert len(label) == q*q
    lines = [[label[x, product[a][x] ^ b] for x in range(q)] + [q*q+a]
             for a in range(q) for b in range(q)]
    lines += [[label[x,y] for y in range(q)] + [q*q+q] for x in range(q)]
    lines.append(list(range(q*q, v)))
    assert len(lines) == v and all(len(set(line)) == q+1 for line in lines)
    H = m*q
    L = 3*H//8
    empty_in_block = [0]*(q//m)
    all_lags = np.zeros(v, dtype=np.int64)
    window_hist = np.zeros(q+2, dtype=np.int64)
    samplewise_perfect = 0
    total_defect = 0
    infinity_defect = None
    for row in lines:
        coordinates = np.array(row, dtype=np.int64)
        block_hits = np.bincount(coordinates[coordinates<q*q]//H, minlength=q//m)
        for b, n in enumerate(block_hits):
            empty_in_block[b] += n == 0
        lags = np.bincount(((coordinates[:,None]-coordinates[None,:])%v).ravel(), minlength=v)
        all_lags += lags
        defect = int(np.sum((lags[1:] - 1)**2))
        assert defect == int(np.sum(lags[1:] * (lags[1:] - 1)))
        total_defect += defect
        if row is lines[-1]:
            infinity_defect = defect
        samplewise_perfect += defect == 0
        marks = np.zeros(v, dtype=np.int64)
        marks[coordinates] = 1
        prefix = np.concatenate(([0], np.cumsum(np.concatenate((marks, marks[:L-1])))))
        window_hist += np.bincount(prefix[L:] - prefix[:-L], minlength=q+2)
    assert all_lags[0] == v*(q+1) and np.all(all_lags[1:]==v)
    assert min(empty_in_block) >= q*(s-m)
    assert int(sum(window_hist)) == v*v
    assert int(window_hist[0]) >= (q//m)*(H-L+1)*q*(s-m)
    assert 16*s*int(window_hist[0]) >= v*v
    assert samplewise_perfect < v
    assert infinity_defect == 2*q*(q+1)*(q-1)//3 and total_defect >= infinity_defect
    mu = Fraction((q+1)*L, v)
    moment = sum(int(n)*max(Fraction(0), mu-i)**8 for i,n in enumerate(window_hist))/(v*v)
    return {'s':s, 'q':q, 'v':v, 'm':m, 'block_length':H, 'window_length':L,
            'all_pair_lags_verified':v, 'samplewise_perfect_lines':samplewise_perfect,
            'minimum_empty_lines_per_grid':int(min(empty_in_block)),
            'infinity_line_difference_defect':infinity_defect,
            'mean_difference_defect':str(Fraction(total_defect,v)),
            'empty_line_window_pairs':int(window_hist[0]), 'total_line_window_pairs':v*v,
            'empty_probability':str(Fraction(int(window_hist[0]),v*v)),
            'negative_eighth_moment':str(moment)}


def scaling(h):
    s, r = 2**(16*h), 2**(7*h)
    q, m = s*s, 4*r
    v = q*q+q+1
    H, L = m*q, 3*q*r//2
    assert s % m == 0 and 2*m <= s and L <= H//2
    mu = Fraction((q+1)*L, v)
    probability_bound = Fraction((q//m)*(H-L+1)*q*(s-m), v*v)
    assert probability_bound >= Fraction(1,16*s) and mu >= r
    ratio_bound = Fraction(r**4,16*s)
    assert ratio_bound == Fraction(2**(12*h),16)
    return {'h':h, 's_exponent_base_2':16*h, 'r_exponent_base_2':7*h,
            'guaranteed_negative_eighth_moment_over_r4':str(ratio_bound)}


if __name__ == '__main__':
    print(json.dumps({'scope':'Stationary projective-line ensemble. Every nonzero lag is exact after averaging over lines. No assertion of perfect differences in every sample.',
        'finite_models':[enumerate_model(2,1,0b111),enumerate_model(4,2,0b10011),
                         enumerate_model(8,4,0b1000011)],
        'parameter_checks':[scaling(h) for h in (1,2,4,8,16)]},indent=2))
