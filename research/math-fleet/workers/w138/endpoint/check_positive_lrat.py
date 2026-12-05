"""Replay every positive reverse unit propagation step needed for the empty clause."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import time


def verify(cnf, proof):
    started = time.monotonic()
    database = {}
    for line in cnf.read_text().splitlines():
        if line.startswith('p'):
            _, _, variables, count = line.split()
            continue
        if not line.strip() or line.startswith('c'):
            continue
        row = tuple(map(int,line.split()))
        assert row[-1] == 0 and 0 not in row[:-1]
        database[len(database)+1] = row[:-1]
    assert len(database) == int(count)
    active = set(database)
    learned = {}
    final = None
    for line in proof.open():
        words = line.split()
        if not words:
            continue
        if words[1] == 'd':
            for i in map(int,words[2:-1]):
                active.discard(i)
            continue
        values = list(map(int,words))
        index = values[0]
        sep = values.index(0,1)
        clause = tuple(values[1:sep])
        hints = tuple(values[sep+1:-1])
        assert values[-1] == 0 and index not in database
        assert all(0 < h < index and h in active for h in hints)
        database[index] = clause
        active.add(index)
        learned[index] = hints
        if not clause:
            final = index
            break
    assert final is not None
    needed = {final}
    for index,hints in reversed(learned.items()):
        if index in needed:
            needed.update(hints)
    stats = Counter()
    for index,hints in learned.items():
        if index not in needed:
            continue
        clause = database[index]
        trail = {-x for x in clause}
        assert not any(-x in trail for x in trail)
        conflict = False
        for j,h in enumerate(hints):
            other = database[h]
            assert not any(x in trail for x in other), (index,h,'satisfied reference')
            unassigned = {x for x in other if -x not in trail}
            if not unassigned:
                assert j == len(hints)-1
                conflict = True
                break
            assert len(unassigned) == 1, (index,h,unassigned)
            trail.update(unassigned)
        assert conflict, index
        stats.update(learned=1,hints=len(hints),learned_literals=len(clause))
    assert database[final] == ()
    raw = proof.read_bytes()
    return {'cnf':cnf.name,'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),
            'proof':proof.name,'proof_sha256':hashlib.sha256(raw).hexdigest(),
            'variables':int(variables),'input_clauses':int(count),
            'needed_input_clauses':sum(n<=int(count) for n in needed),**stats,
            'proof_bytes':len(raw),'gzip_bytes':len(gzip.compress(raw,mtime=0)),
            'elapsed_seconds':round(time.monotonic()-started,4),
            'verdict':'UNSAT; every used positive RUP step replayed'}


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('stem',type=Path)
    a = p.parse_args()
    result = verify(a.stem.with_suffix('.cnf'),a.stem.with_suffix('.lrat'))
    a.stem.with_suffix('.verified.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
