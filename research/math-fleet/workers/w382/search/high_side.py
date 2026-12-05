"""Certify 45-position fibers using mixed progressions and disjoint original rows."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from dense_catalogue import high_masks
from verify_fiber import derive, replay


def row_map(fixed, parity, n=45):
    roots = {}
    for d in range(1, (n-1)//3+1):
        for a in range(n-3*d):
            coords = [a+j*d for j in range(4)]
            seen = [i//2 for i in coords if i%2 == parity]
            if any(not (fixed >> j & 1) for j in seen):
                continue
            other = sum(1 << (i//2) for i in coords if i%2 != parity)
            assert other
            roots.setdefault(other, (a,d))
    return roots


def certify(fixed, parity, total=23, selected=0, excluded=0):
    width = 22+parity
    roots = row_map(fixed, parity)
    rows = sorted(roots)
    cap = total-fixed.bit_count()
    tree = derive(rows, cap, width, selected, excluded)
    assert replay(tree, rows, cap, width, selected, excluded) == len(tree)
    nodes = iter(tree)
    stats = Counter()

    def original(ones, exclude, units):
        term = next(nodes)
        if term[0] == "split":
            _,i,new = term
            return ["s", 2*i+(1-parity), original(ones | 1<<i, exclude, units | new),
                    original(ones, exclude | 1<<i, units | new)]
        representatives = {f & ~ones:roots[f] for f in rows}
        yes = {2*j+parity for j in range(23-parity) if fixed >> j & 1}
        yes.update(2*j+(1-parity) for j in range(width) if ones >> j & 1)
        no = {2*j+parity for j in range(23-parity) if not (fixed >> j & 1)}
        no.update(2*j+(1-parity) for j in range(width) if exclude >> j & 1)
        assert not yes & no and all(0<=x<45 for x in yes | no)
        if term[0] == "conflict":
            a,d = representatives[0]
            assert all(a+j*d in yes for j in range(4))
            stats["conflict"] += 1
            return ["c",a,d]
        _,new,disjoint=term
        omitted=list(no)
        table=[representatives[1<<i] for i in range(width) if (units|new)>>i & 1]
        table.extend(representatives[r] for r in disjoint)
        for a,d in table:
            assert 0<=a and 0<d and a+3*d<45
            residual = [a+j*d for j in range(4) if a+j*d not in yes]
            assert residual
            omitted.extend(residual)
        assert len(omitted)==len(set(omitted)) and 45<=total+len(no)+len(table)
        stats["packings"] += 1
        stats["progressions"] += len(table)
        return ["p",table]

    result = original(selected,excluded,0)
    assert next(nodes,None) is None
    return result, {"fixed":fixed,"parity":parity,"nodes":len(tree),**stats}


def run():
    all_stats=[]
    for p,k in [(0,14),(1,13),(0,13)]:
        words=list(high_masks(23-p,k))
        results=[certify(f,p)[1] for f in words]
        total=Counter()
        for r in results:
            total.update({n:v for n,v in r.items() if n in ("nodes","packings","conflict","progressions")})
        all_stats.append({"fixed_side":p,"fixed_population":k,"fibers":len(words),"bounds":dict(total),
                          "largest_fiber_nodes":max(r["nodes"] for r in results),
                          "results_sha256":hashlib.sha256(json.dumps(results,separators=(",",":")).encode()).hexdigest()})
    return all_stats


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
