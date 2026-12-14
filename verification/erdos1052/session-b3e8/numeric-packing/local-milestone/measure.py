#!/usr/bin/env python3
"""Measure reversible Nat-only certificate packing; this is not a Lean proof."""
import collections
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PLAN = ROOT.parent / 'numeric-suffix' / 'plan.json'
plan = json.loads(PLAN.read_text())
rows = plan['rows']
patterns = list('0123456789abcdef')
sequences = [[int(c, 16) for c in row['original'][2:]] for row in rows]
assert len(rows) == 922
assert all('0x' + ''.join(patterns[t] for t in s) == r['original'].lower()
           for s, r in zip(sequences, rows))
original_bytes = sum(len(row['original']) for row in rows)
targets = [64, 128, 256, 512, 1024]
reports = []

def snapshot():
    width = (len(patterns) - 1).bit_length()
    dictionary = sum((len(p) + (int(p, 16) << 4)) << (36*i)
                     for i, p in enumerate(patterns))
    packed = []
    for row, seq in zip(rows, sequences):
        code = 1
        for t in seq:
            code = (code << width) | t
        rest, result, shift = code, 0, 0
        while rest > 1:
            token, rest = rest & ((1 << width) - 1), rest >> width
            entry = (dictionary >> (36*token)) & ((1 << 36) - 1)
            length, value = entry & 15, entry >> 4
            result += value << shift
            shift += 4*length
        assert result == int(row['original'], 16)
        expr = 'd 0x' + format(code, 'x')
        chosen = expr if len(expr) < len(row['original']) else row['original']
        packed.append({**row, 'tokens':len(seq), 'packed_code':'0x'+format(code,'x'),
                       'packed_expression':expr, 'chosen':chosen})
    dict_literal = '0x' + format(dictionary, 'x')
    helper = ('def unpack (fuel code : Nat) : Nat :=\n'
              '  match fuel with\n'
              '  | 0 => 0\n'
              '  | k+1 => if code <= 1 then 0 else\n'
              f'      let z := ({dict_literal} >>> (36 * (code % {1 << width}))) % 0x1000000000\n'
              f'      (z >>> 4) + (unpack k (code >>> {width}) <<< (4 * (z % 16)))\n'
              'def d (code : Nat) : Nat := unpack (Nat.log2 code + 1) code\n')
    size = len(helper.encode()) + sum(len(r['chosen']) for r in packed)
    out = {'schema':'e1052-nat-dictionary-measurement-v1', 'session_id':plan['session_id'],
           'status':'PYTHON_ROUNDTRIP_ONLY_LEAN_IDENTITIES_PENDING',
           'source_sha256':plan['source_sha256'], 'row_count':len(rows),
           'dictionary_entries':len(patterns), 'token_width':width,
           'original_literal_bytes':original_bytes, 'expression_and_helper_bytes':size,
           'savings':original_bytes-size, 'helper_bytes':len(helper.encode()),
           'packed_rows':sum(r['chosen'] != r['original'] for r in packed),
           'max_tokens':max(len(s) for s in sequences),
           'all_922_python_identities':True, 'lean_identities_accepted':False,
           'patterns':patterns[:], 'helper':helper, 'rows':packed}
    path = ROOT / f'plan-{len(patterns)}.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    report = {k:v for k,v in out.items() if k not in ['patterns','helper','rows']}
    report['plan_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    reports.append(report)
    print(json.dumps(report), flush=True)

while len(patterns) < max(targets):
    pairs = collections.Counter((a,b) for s in sequences for a,b in zip(s,s[1:])
                                if len(patterns[a])+len(patterns[b]) <= 8)
    if not pairs:
        break
    pair, count = pairs.most_common(1)[0]
    if count < 2:
        break
    new_id = len(patterns)
    patterns.append(patterns[pair[0]]+patterns[pair[1]])
    updated = []
    for seq in sequences:
        result, i = [], 0
        while i < len(seq):
            if i+1 < len(seq) and (seq[i],seq[i+1]) == pair:
                result.append(new_id)
                i += 2
            else:
                result.append(seq[i])
                i += 1
        updated.append(result)
    sequences = updated
    if len(patterns) in targets:
        snapshot()
(ROOT/'measurement-summary.json').write_text(json.dumps(reports, indent=2)+'\n')
