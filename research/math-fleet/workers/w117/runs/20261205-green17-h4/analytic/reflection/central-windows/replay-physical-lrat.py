"""Independently replay an additive LRAT against 21,616 original 279-site AP clauses and the stated physical units."""
import argparse
import hashlib
import json
from pathlib import Path


def clause(literals):
    pos = neg = 0
    for lit in literals:
        assert 1 <= abs(lit) <= 279
        bit = 1 << (abs(lit) - 1)
        if lit > 0:
            pos |= bit
        else:
            neg |= bit
    assert not pos & neg
    return pos, neg


def initial(pairs, last_blue, chosen, earlier):
    def label(x):
        return 277-x if 139 <= x < 278 and 277-x in pairs else x
    rows = [None]
    for n,sign in [(3,-1), (17,1)]:
        for delta in range(1,278//(n-1)+1):
            for start in range(279-(n-1)*delta):
                rows.append(clause(sign*(1+label(start+i*delta)) for i in range(n)))
    assert len(rows) == 21617
    facts = [279] + ([-277,-278] if last_blue else []) + [-1-i for i in earlier] + [1+chosen]
    rows.extend(clause([lit]) for lit in facts)
    return rows


def check(path, pairs, last_blue, chosen, earlier):
    rows = initial(pairs,last_blue,chosen,earlier)
    source = len(rows)-1
    hints = count = size = 0
    empty = False
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for line in f:
            digest.update(line)
            size += len(line)
            values = list(map(int,line.split()))
            i = values.index(0)
            assert i >= 1 and values[-1] == 0 and not empty
            assert values[0] == len(rows)
            pos,neg = clause(values[1:i])
            tr,fa = neg,pos
            proof = values[i+1:-1]
            assert proof
            for j,h in enumerate(proof):
                assert 0 < h < len(rows)
                p,n = rows[h]
                assert not ((p & tr) | (n & fa)), (values[0],h,"satisfied")
                pending = (p | n) & ~(tr | fa)
                if j+1 == len(proof):
                    assert pending == 0, (values[0],h,"not contradictory")
                else:
                    assert pending and pending & (pending-1) == 0, (values[0],h,"not unit")
                    if pending & p:
                        tr |= pending
                    else:
                        fa |= pending
                hints += 1
            rows.append((pos,neg))
            empty = pos == neg == 0
            count += 1
    assert empty
    return dict(rawRows=source,learned=count,hints=hints,bytes=size,sha256=digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("proof",type=Path)
    parser.add_argument("--choose-range",type=int,nargs=2)
    parser.add_argument("--rank",type=int)
    parser.add_argument("--character",type=int)
    parser.add_argument("--chosen",type=int,required=True)
    parser.add_argument("--earlier",default="-")
    parser.add_argument("--last-blue",action="store_true")
    a = parser.parse_args()
    if a.choose_range:
        lo,hi = a.choose_range
        assert a.rank is None and 0 <= lo <= hi <= 138
        pairs = set(range(lo,hi+1))
    else:
        assert 2 <= a.rank <= 7 and 0 < a.character < 2 ** a.rank
        pairs = {i for i in range(139) if (((1+i%(2**a.rank-1)) & a.character).bit_count()) % 2}
    earlier = [] if a.earlier=="-" else list(map(int,a.earlier.split(",")))
    print(json.dumps(check(a.proof,pairs,a.last_blue,a.chosen,earlier),sort_keys=True))
