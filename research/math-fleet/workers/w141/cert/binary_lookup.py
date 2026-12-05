"""Measure an alternative transition lookup against every admissible neighbor mask."""
from ast import literal_eval
import argparse
from itertools import combinations
from pathlib import Path
import re


def lookup(rows, key):
    lo, hi, comparisons = 0, len(rows), 0
    while lo < hi:
        mid = (lo + hi) // 2
        entry = rows[mid]
        comparisons += 1
        if entry[0] == key:
            return entry[1:], comparisons
        if entry[0] < key:
            lo = mid + 1
        else:
            hi = mid
    return (1, 0), comparisons


def check(path):
    text = path.read_text()
    rows = [literal_eval('(' + line + ')') for line in
            re.findall(r'private def cardRow\d+ : QuotientRow :=\n  ⟨(.*)⟩', text)]
    masks = [sum(1 << i for i in labels) for n in range(5)
             for labels in combinations(range(20), n)]
    assert len(masks) == 6196
    linear_steps = binary_steps = total_masks = 0
    for _, _, _, _, raw in rows:
        entries = sorted(raw)
        keys = [e[0] for e in entries]
        oracle = {e[0]: e[1:] for e in entries}
        assert len(oracle) == len(entries)
        assert all(0 <= k < (1 << 20) and k.bit_count() <= 4 for k in keys)
        for key in masks:
            result, comparisons = lookup(entries, key)
            assert result == oracle.get(key, (1, 0))
            total_masks += 1
            if key in oracle:
                binary_steps += comparisons
        linear_steps += len(raw) * (len(raw) + 1) // 2
    print(f'{len(rows)} rows, {total_masks} exhaustive row-mask checks. '
          f'Comparisons of keys on used transitions: {linear_steps} linear; {binary_steps} binary.')


LOOKUP = """def sortedAction (xs : Array (ℕ × ℕ × ℕ)) (key : ℕ) : ℕ × ℕ :=
  let rec search : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, _, _ => (1, 0)
    | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let entry := xs.getD mid (0, 1, 0)
        if entry.1 == key then entry.2 else
          if entry.1 < key then search fuel (mid + 1) hi else search fuel lo mid
      else (1, 0)
  search 12 0 xs.size"""


def render(source, dest):
    text = source.read_text()
    header = '  transitions : List (ℕ × ℕ × ℕ)'
    assert text.count(header) == 1
    text = text.replace(header, '  transitions : Array (ℕ × ℕ × ℕ)')
    text = text.replace('\ndef actionOK ', '\n'+LOOKUP+'\n\ndef actionOK ')
    for row, entry in [('row', 'a'), ('r', 't')]:
        pattern = re.compile(r'\(\('+row+r'\.transitions\.find\? \(fun '+entry+r' => '+
                             entry+r'\.1 == stateKey B\)\)\.map Prod\.snd\)\.getD \(1, ?0\)')
        text, n = pattern.subn('sortedAction '+row+'.transitions (stateKey B)', text)
        assert n == 1
    def literal(x):
        if isinstance(x, int):
            return str(x)
        left, right = ('[', ']') if isinstance(x, list) else ('(', ')')
        return left + ','.join(map(literal,x)) + right
    def row(match):
        n,edges,pivot,blocks,table = literal_eval('('+match[2]+')')
        assert len(table) < (1 << 12)
        numeric = [literal(x) for x in [n, edges, pivot, blocks]]
        return match[1] + ', '.join(numeric+['#'+literal(sorted(table))])+'⟩'
    text, count = re.subn(r'(private def cardRow\d+ : QuotientRow :=\n  ⟨)([^\n]*)⟩',row,text)
    assert count > 0
    dest.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--render', type=Path)
    args = parser.parse_args()
    check(args.source)
    if args.render:
        render(args.source, args.render)
