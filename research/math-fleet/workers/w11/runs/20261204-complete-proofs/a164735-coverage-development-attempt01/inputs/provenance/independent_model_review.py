"""Independent finite checks of the unbounded arithmetic model's formulas.

This checks the interval and histogram formulas against direct sorted decimal
subtraction. It is research evidence, not an official Lean checker receipt.
"""
from pathlib import Path
import hashlib
import itertools
import json
import random


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for k in range(n+1):
        for tail in compositions(n-k, parts-1):
            yield (k,)+tail


def check(h):
    n = sum(h)
    p = [0]
    for a in h:
        p.append(p[-1]+a)
    gaps = [0]*10
    for i in range(10):
        for j in range(i+1, 10):
            gaps[j-i] += max(0, min(p[i+1],n-p[j])-max(p[i],n-p[j+1]))
    ds = [d for d in range(10) for _ in range(h[d])]
    explicit = [0]*10
    strict_pairs = []
    for a,b in zip(ds, reversed(ds)):
        if a < b:
            explicit[b-a] += 1
            strict_pairs.append((a,b))
    assert gaps == explicit, h
    pairs = sum(gaps)
    if not pairs:
        assert len(set(ds)) <= 1
        return False
    outer = max(d for d in range(1,10) if gaps[d])
    inner = min(d for d in range(1,10) if gaps[d])
    middle = n-2*pairs
    assert middle >= 0
    center_digit = ds[pairs] if middle else 0
    assert ds[pairs:n-pairs] == [center_digit]*middle
    assert all(not(i < k and j < ell)
               for i,j in strict_pairs for k,ell in strict_pairs)
    if middle:
        assert all(i <= center_digit <= j for i,j in strict_pairs)
    rebuilt = [sum(int(d==i)+int(d==j) for i,j in strict_pairs)
               + (middle if d==center_digit else 0) for d in range(10)]
    assert rebuilt == list(h)
    expected = [gaps[d]+gaps[9-d]+(middle if d==9 else 0)
                +int(d==10-outer)-int(d==9-outer)
                +int(d==inner-1)-int(d==inner) for d in range(10)]
    assert min(expected) >= 0 and sum(expected) == n
    value = sum(d*10**i for i,d in enumerate(ds))
    reverse_value = sum(d*10**i for i,d in enumerate(reversed(ds)))
    out = value-reverse_value
    actual_ds = [] if out == 0 else list(map(int,str(out)))
    full = pairs >= 2 or outer >= 2
    assert (len(actual_ds)==n) == full, h
    if full:
        actual = [actual_ds.count(d) for d in range(10)]
        assert expected == actual, (h,expected,actual)
    return full


def main():
    count = full = 0
    for n in range(9):
        for h in compositions(n,10):
            full += check(h)
            count += 1
    rng=random.Random(164735)
    for _ in range(3000):
        h=tuple(rng.randrange(30) for _ in range(10))
        full += check(h)
        count += 1
    p=Path(__file__).resolve()
    result={'official_checked':False,'research_only':True,
            'method':'Direct sorted decimal subtraction, separate implementation',
            'histograms_checked':count,'full_width_histograms_checked':full,
            'all_widths_through':8,'random_histograms':3000,
            'random_seed':164735,'random_count_per_digit_range':[0,29],
            'gap_overlap_formula':True,'full_width_criterion':True,
            'output_histogram_formula':True,
            'noncrossing_chain_completeness':True,'center_reconstruction':True,
            'limitations':'Finite corroboration only; the unbounded mathematical argument is reviewed separately.',
            'verifier_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    p.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
