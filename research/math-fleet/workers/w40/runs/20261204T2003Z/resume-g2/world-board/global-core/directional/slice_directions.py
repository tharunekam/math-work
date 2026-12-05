"""Derive a four-bit destination mask for each geometric unit-propagation visit and replay every world."""
import argparse
import collections
import hashlib
import json
import lzma
from pathlib import Path

def addr(x):
    return 2 * (abs(x) - 1) + int(x > 0)

def outputs(clause, board, live):
    if len(clause) == 1:
        return (live,)
    if len(clause) == 2:
        return (board[clause[1]^1]&live, board[clause[0]^1]&live)
    f,g,h = (board[x^1] for x in clause[:3])
    if len(clause) == 3:
        return (g&h&live, f&h&live, f&g&live)
    k = board[clause[3]^1]
    return (g&h&k&live, f&h&k&live, f&g&k&live, f&g&h&live)

def solve(cnf, seeds, pool_file, schedule, out):
    clauses = [tuple(addr(int(x)) for x in line.split()[:-1]) for line in cnf.read_text().splitlines() if line and line[0] not in 'cp']
    worlds = seeds.read_text().splitlines()
    pool = sorted(map(int,pool_file.read_text().split()))
    baseline = json.loads(lzma.decompress(schedule.read_bytes()))[0]
    initial = [0]*2080
    for i, seed in enumerate(worlds):
        for lit in seed.split()[1:]:
            initial[addr(int(lit))] |= 1<<i
    board = initial.copy()
    allmask = (1<<len(worlds))-1
    live = allmask
    required = [0]*2080
    history = []
    for wave in range(100):
        if not live:
            break
        for i in pool:
            if not live:
                break
            c = clauses[i]
            row = []
            for t,(lit,mask) in enumerate(zip(c,outputs(c,board,live),strict=True)):
                fresh = mask & ~board[lit]
                if not fresh:
                    continue
                board[lit] |= fresh
                row.append((t,lit,fresh))
                dead = fresh & board[lit^1] & live
                if dead:
                    live ^= dead
                    required[lit] |= dead
                    required[lit^1] |= dead
            if row:
                history.append((wave,i,row))
    assert live == 0
    waves = [[] for _ in baseline]
    for w,i,events in reversed(history):
        directions = 0
        for t,lit,fresh in reversed(events):
            need = required[lit] & fresh
            if not need:
                continue
            required[lit] ^= need
            directions |= 1<<t
            for rhs in clauses[i]:
                if rhs != lit:
                    required[rhs^1] |= need
        if directions:
            waves[w].append((i,directions))
    assert all((need & ~given) == 0 for need,given in zip(required,initial,strict=True))
    for wave,baseline_wave in zip(waves,baseline,strict=True):
        wave.reverse()
        assert [i for i,_ in wave] == baseline_wave
    board = initial.copy()
    original = selected = 0
    profile = collections.Counter()
    for wave in waves:
        for i,directions in wave:
            c = clauses[i]
            original += len(c)
            selected += directions.bit_count()
            profile[(len(c),directions.bit_count())] += 1
            next_values = outputs(c,board,allmask)
            for t,(lit,bits) in enumerate(zip(c,next_values,strict=True)):
                if directions&(1<<t):
                    board[lit] |= bits
    conflicts = 0
    for i in range(0,2080,2):
        conflicts |= board[i] & board[i+1]
    assert conflicts == allmask
    nibbles = [[d for _,d in w] for w in waves]
    payload = json.dumps(nibbles,separators=(',',':')).encode()
    compressed = lzma.compress(payload,preset=6)
    sha = lambda s:hashlib.sha256(s).hexdigest()
    (out/'directions.json.xz').write_bytes(compressed)
    stats = dict(pairs=1899,worlds=len(worlds),rows=len(pool),waves=len(waves),row_visits=sum(map(len,waves)),undirected_destinations=original,selected_destinations=selected,destination_profile={f'{width}:{used}':n for (width,used),n in sorted(profile.items())},inputs={f.name:sha(f.read_bytes()) for f in (cnf,seeds,pool_file,schedule)},raw_sha256=sha(payload),xz_sha256=sha(compressed),xz_bytes=len(compressed))
    (out/'summary.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(stats,flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('cnf','worlds','pool','schedule','out'):
        p.add_argument(name,type=Path)
    a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    solve(a.cnf,a.worlds,a.pool,a.schedule,a.out)
