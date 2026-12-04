"""Generate a candidate Lean bit-vector sublemma and check its CNF correspondence."""
import collections
import hashlib
import json
from pathlib import Path
import random


ROOT = Path(__file__).resolve().parent
WIDTH = 218
FIXED_RED = (101, 108, 112, 217)
FIXED_BLUE = (109, 110, 111)
MAX_MASK = (1 << WIDTH) - 1
RED_MASK = sum(1 << i for i in FIXED_RED)
FIXED_MASK = RED_MASK + sum(1 << i for i in FIXED_BLUE)


def doubled_offsets(offsets, shift):
    return offsets | {shift + i for i in offsets}


def blue_offsets(d):
    offsets = {0}
    for multiplier in (1, 2, 4, 7):
        offsets = doubled_offsets(offsets, multiplier * d)
    assert offsets == {k * d for k in range(15)}
    return sorted(offsets)


def pattern_masks(red, d):
    red3 = red & (red >> d) & (red >> (2 * d))
    blue = MAX_MASK ^ red
    for multiplier in (1, 2, 4, 7):
        blue &= blue >> (multiplier * d)
    return red3, blue


def check():
    clauses = []
    for d in range(1, 109):
        for start in range(WIDTH - 2 * d):
            sites = (start, start + d, start + 2 * d)
            # A negative literal for the fixed red endpoint is false.
            clauses.append(tuple(-(i + 1) for i in sites if i != 217))
    for d in range(1, 16):
        offsets = blue_offsets(d)
        for start in range(WIDTH - max(offsets)):
            sites = tuple(start + o for o in offsets)
            # A positive literal for the red endpoint satisfies this clause.
            if 217 not in sites:
                clauses.append(tuple(i + 1 for i in sites))
    clauses.extend((i + 1,) for i in FIXED_RED if i != 217)
    clauses.extend((-(i + 1),) for i in FIXED_BLUE)
    cnf = ROOT / 'canonical-child1-r101.cnf'
    originals = [tuple(map(int, line.split()[:-1])) for line in cnf.read_text().splitlines()
                 if line and line[0] not in 'cp']
    assert collections.Counter(clauses) == collections.Counter(originals)
    rng = random.Random(217)
    masks = [0, MAX_MASK, RED_MASK, MAX_MASK ^ FIXED_MASK] + [rng.getrandbits(WIDTH) for _ in range(18)]
    for red in masks:
        for d in range(1, 109):
            red3, blue15 = pattern_masks(red, d)
            for length, color, bits in ((3, 1, red3), (15, 0, blue15)):
                expected = sum(1 << start for start in range(max(0, WIDTH - (length - 1) * d))
                               if all((red >> (start + k * d)) & 1 == color for k in range(length)))
                assert bits == expected
    return dict(width=WIDTH, child_cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                red_distances=108, blue_distances=15, red_three_terms=11664,
                red_pairs_at_endpoint=108, blue_fifteen_terms=1575, fixed_units=6,
                total_clauses=len(clauses), exact_clause_multiset_equal=True,
                tested_masks=len(masks), tested_distances_each=108, kernel_checked=False)


def lean():
    header = """import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace Green14ChildPacked

def redRun (r : BitVec 218) (d : Nat) : BitVec 218 :=
  r &&& (r >>> d) &&& (r >>> (2 * d))

def blueRun (r : BitVec 218) (d : Nat) : BitVec 218 :=
  let b := ~~~r
  let b2 := b &&& (b >>> d)
  let b4 := b2 &&& (b2 >>> (2 * d))
  let b8 := b4 &&& (b4 >>> (4 * d))
  b8 &&& (b8 >>> (7 * d))

theorem impossible (r : BitVec 218)"""
    args = [f'    (fixed : r &&& {FIXED_MASK} = {RED_MASK})']
    args.extend(f'    (hr{d} : redRun r {d} = 0)' for d in range(1, 109))
    args.extend(f'    (hb{d} : blueRun r {d} = 0)' for d in range(1, 16))
    return header + '\n' + '\n'.join(args) + """ : False := by
  simp only [redRun, blueRun] at *
  bv_decide

end Green14ChildPacked
"""


if __name__ == '__main__':
    report = check()
    path = ROOT / 'Green14ChildBitVector.lean'
    path.write_text(lean())
    report['sublemma_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / 'bitvector-coverage.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))
