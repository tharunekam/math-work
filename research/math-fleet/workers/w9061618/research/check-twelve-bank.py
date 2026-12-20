"""Reorder the twelve-color witnesses into the kernel's uncovered-pair order."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

PIN = '96ce3ef1f39aefb9e515119e99ed428b30133638b86c983fa87b6965632f8653'
EXPECTED = {6: 1, 7: 48, 8: 367, 9: 620, 10: 5401, 11: 2494}

def convert(folder):
    rows = []
    digest = hashlib.sha256()
    counts = {}
    seen = set()
    assignments = 0
    pages = sorted(folder.glob('twelve-*.jsonl'))
    assert len(pages) == 18
    for page in pages:
        for text in page.read_text().splitlines():
            large, code = json.loads(text)
            ident = tuple(sorted(large))
            assert ident not in seen
            seen.add(ident)
            pairs = [(1 << i) + (1 << j) for i in range(13) for j in range(i)]
            keys = large + [e for e in pairs if all(m & e != e for m in large)]
            colors = [int(d, 16) for d in code]
            assert len(colors) == len(keys) == len(set(keys))
            digest.update(bytes(colors))
            used = [0] * 12
            sorted_map = dict(zip(sorted(keys), colors))
            for mask in keys:
                c = sorted_map[mask]
                assert c < 12 and used[c] & mask == 0
                used[c] |= mask
            packed = sum(sorted_map[m] << (4*i) for i,m in enumerate(keys))
            rows.append((large, packed, len(keys)))
            counts[len(large)] = counts.get(len(large), 0) + 1
            assignments += len(keys)
    assert digest.hexdigest() == PIN and counts == EXPECTED and assignments == 496692
    return rows

def make_module(rows, start, size):
    assert 0 <= start < len(rows) and size > 0
    selected = rows[start:start+size]
    name = f'E19TwelveAt{start}Count{len(selected)}'
    body = ['import E19FastPacked', '', 'namespace '+name, 'open E19Packed',
            'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
            'def rows : List (List Nat × Nat) := [']
    body.append(',\n'.join('  (['+','.join(map(str,m))+'],'+hex(c)+')' for m,c,_ in selected))
    body += [']','theorem certified : rows.all (good 12) = true :=',
             '  Fast.all_good 12 rows (by decide +kernel)', '#print axioms certified','end '+name,'']
    return name, '\n'.join(body), sum(s for _,_,s in selected)

def check_module(rows, lean, stage, start, size):
    name, source, count = make_module(rows, start, size)
    (stage/(name+'.lean')).write_text(source)
    command = [str(lean.resolve()), '-j1', '-DwarningAsError=true', '-DElab.async=false',
               '--json', '-o', name+'.olean', name+'.lean']
    result = subprocess.run(command, cwd=stage, env={**os.environ,'LEAN_PATH':'.'}, capture_output=True)
    expected = "'"+name+".certified' depends on axioms: [propext, Classical.choice, Quot.sound]"
    records = [json.loads(line) for line in result.stdout.splitlines()]
    verified = (result.returncode == 0 and not result.stderr and len(records) == 1
                and records[0]['severity'] == 'information' and records[0]['data'] == expected)
    receipt = dict(command=command, exit_status=result.returncode, stdout=result.stdout.decode(),
                   stderr=result.stderr.decode(), verified=verified, first=start,
                   cases=min(len(rows)-start,size), assignments=count,
                   source_sha256=hashlib.sha256(source.encode()).hexdigest(), bank_sha256=PIN)
    (stage/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)
    if not verified:
        raise SystemExit(1)
    return receipt

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('lean', type=Path)
    ap.add_argument('stage', type=Path)
    ap.add_argument('start', type=int)
    ap.add_argument('size', type=int)
    ap.add_argument('--stop', type=int, help='Exclusive end of a contiguous interval, in bank order.')
    args = ap.parse_args()
    rows = convert(args.folder)
    stop = min(args.start + args.size, len(rows)) if args.stop is None else args.stop
    if not (0 <= args.start < stop <= len(rows) and args.size > 0):
        ap.error('expected a nonempty interval within the 8,931 models and a positive chunk size')
    stage = args.stage.resolve()
    manifest = []
    for start in range(args.start, stop, args.size):
        manifest.append(check_module(rows, args.lean, stage, start, min(args.size, stop-start)))
    assert sum(r['cases'] for r in manifest) == stop-args.start
    assert sum(r['assignments'] for r in manifest) == sum(n for _,_,n in rows[args.start:stop])
    (stage/f'interval-{args.start}-{stop}.json').write_text(json.dumps({
        'first':args.start, 'stop':stop,
        'models':stop-args.start, 'assignments':sum(r['assignments'] for r in manifest),
        'bank_sha256':PIN, 'chunks':[r['source_sha256'] for r in manifest]
    },indent=2)+'\n')
