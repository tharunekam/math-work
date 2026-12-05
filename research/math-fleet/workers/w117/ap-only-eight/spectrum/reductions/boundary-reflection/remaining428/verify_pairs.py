#!/usr/bin/env python3
"""Replay every reflected signed pair, using positive RUP for conflicts and two watches for survivors."""
import argparse
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import struct


class Watched:
    def __init__(self, clauses):
        self.clauses = clauses
        self.positions = [[0, 1] for _ in clauses]
        self.by_literal = defaultdict(list)
        self.units = []
        for i, row in enumerate(clauses):
            if len(row) == 1:
                self.units.append(row[0])
            else:
                self.by_literal[row[0]].append(i)
                self.by_literal[row[1]].append(i)

    def survives(self, initial):
        truth = set()
        work = deque()
        def add(literal):
            if -literal in truth:
                return False
            if literal not in truth:
                truth.add(literal)
                work.append(literal)
            return True
        if not all(add(x) for x in self.units + initial):
            return False
        while work:
            dead = -work.popleft()
            watched = self.by_literal[dead]
            i = 0
            while i < len(watched):
                index = watched[i]
                row = self.clauses[index]
                positions = self.positions[index]
                side = 0 if row[positions[0]] == dead else 1
                other = row[positions[1-side]]
                if other in truth:
                    i += 1
                    continue
                target = next((j for j,x in enumerate(row) if j not in positions and -x not in truth),None)
                if target is not None:
                    positions[side] = target
                    self.by_literal[row[target]].append(index)
                    watched[i] = watched[-1]
                    watched.pop()
                    continue
                if not add(other):
                    return False
                i += 1
        return True


def rup(rows, true, hints):
    true = set(true)
    for j, h in enumerate(hints):
        assert 1 <= h <= len(rows)
        row = rows[h-1]
        assert not any(x in true for x in row)
        live = [x for x in row if -x not in true]
        if not live:
            assert j+1 == len(hints)
            return
        assert len(live) == 1
        true.add(live[0])
    raise ValueError("RUP ends without conflict")


def load_json(path, sha=None):
    raw = path.read_bytes()
    if sha:
        assert hashlib.sha256(raw).hexdigest() == sha, str(path)
    return json.loads(raw)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("formula",type=Path)
    parser.add_argument("roster",type=Path)
    parser.add_argument("results",type=Path)
    args = parser.parse_args()
    directory = args.results
    receipt = load_json(directory/"pairs.json")
    raw = args.formula.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == receipt["original_sha256"]
    rows = [list(map(int,line.split()[:-1])) for line in raw.decode("ascii").splitlines()[1:]]
    assert len(rows) == 21602
    propagation = Watched(rows)
    roster = load_json(args.roster,receipt["roster_sha256"])
    tags = (directory/"upper-triangle.bin").read_bytes()
    raw_hints = (directory/"source-hints.u16").read_bytes()
    assert hashlib.sha256(tags).hexdigest() == receipt["tags_sha256"]
    assert hashlib.sha256(raw_hints).hexdigest() == receipt["source_hint_sha256"]
    words = [x[0] for x in struct.iter_unpack("<H",raw_hints)]
    tag_at = hint_at = 0
    incoming = receipt["incoming_ids"]
    counts = [0,0,0]
    partners = {i:0 for i in incoming}
    for position, i in enumerate(incoming):
        for j in incoming[position:]:
            tag = tags[tag_at]
            tag_at += 1
            counts[tag] += 1
            right = roster[j]
            reflected = [(1 if x>0 else -1)*(280-abs(x)) for x in right if abs(x)!=1]
            guard = [1,-2,-3] + roster[i] + reflected
            truth = set(guard)
            impossible = -1 in right or any(-x in truth for x in guard)
            assert (tag==1) == impossible
            if tag==1:
                continue
            if tag==0:
                assert propagation.survives(guard), (i,j)
                partners[i] += 1
                if i != j:
                    partners[j] += 1
                continue
            size = words[hint_at]
            hints = words[hint_at+1:hint_at+1+size]
            hint_at += 1+size
            rup(rows,guard,hints)
    assert tag_at == len(tags) and hint_at == len(words)
    assert [[i,partners[i]] for i in sorted(incoming,key=lambda i:(partners[i],i))] == receipt["ranked_open_partners"]
    for item in load_json(directory/"short-derived-rup.json"):
        rup(rows,[-x for x in item["row"]],item["hints"])
    print(json.dumps({"unordered_pairs":tag_at,"survives_original_propagation":counts[0],
                      "explicit_inconsistencies":counts[1],"positive_RUP":counts[2]},sort_keys=True))


if __name__ == "__main__":
    main()
