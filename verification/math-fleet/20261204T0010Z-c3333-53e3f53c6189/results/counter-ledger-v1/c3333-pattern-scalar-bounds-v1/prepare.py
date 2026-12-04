#!/usr/bin/env python3
"""Check a single proof-body replacement against the exact full V8 input."""
import argparse
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / 'c3333-pattern-normalization-review-v7/PatternNormalization35Review.lean'
OLD = ("theorem pattern_bounds : ∀ i : PatternIndex, ∀ p ∈ pattern i,\n"
       "    p.1 < 17 ∧ p.2 < 17 := by decide +kernel")

def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--emit', type=Path, help="optional new full Lean source path")
    args = p.parse_args()
    old = SOURCE.read_bytes()
    assert sha(old) == 'cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265'
    source = old.decode()
    new = (HERE/'bounds.lean.fragment').read_text().rstrip()
    assert source.count(OLD) == 1 and new.split(':= by')[0] == OLD.split(':= by')[0]
    rendered = source.replace(OLD, new)
    assert rendered.replace(new, OLD) == source
    assert re.findall(r'^theorem (\w+)', rendered, re.M) == re.findall(r'^theorem (\w+)', source, re.M)
    assert len(re.findall(r'^theorem ', rendered, re.M)) == 26
    table = source.split('def catalogRows :',1)[1].split(']',1)[0]
    rows = [tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)]
    assert len(rows) == 658 and len({r[0] for r in rows}) == 658
    cells = [divmod(code, 64) for r in rows for code in r[1:]]
    assert len(cells) == 1974 and all(x < 17 and y < 17 for x,y in cells)
    if args.emit:
        with args.emit.open('x') as f:
            f.write(rendered)
    print(json.dumps({'base_sha256':sha(old),'candidate_sha256':sha(rendered.encode()),
                      'replacement_sha256':sha((HERE/'bounds.lean.fragment').read_bytes()),
                      'rows':len(rows),'cell_occurrences':len(cells),'max_coordinate':max(max(c) for c in cells),
                      'public_statements_unchanged':26,'changed_bodies':['pattern_bounds'],
                      'kernel_tested':False,'oom_line_identified':False}, indent=2))

if __name__ == '__main__':
    main()
