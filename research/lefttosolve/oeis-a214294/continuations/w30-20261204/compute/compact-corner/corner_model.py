"""Factor the complete open-corner hole catalogue, then encode membership at both small corners."""
import hashlib
from itertools import combinations


def group_table(catalogue):
    filtered = [tuple(s) for s in catalogue if all(divmod(p, 64)[0] < 16 and p % 64 < 16 for p in s)]
    pairs = {s for s in filtered if len(s) == 2}
    triples = {s for s in filtered if len(s) == 3}
    assert len(pairs) == 4 and len(triples) == 554 and len(filtered) == 558
    remaining = triples.copy()
    groups = []
    while remaining:
        options = {}
        for t in remaining:
            for pair in combinations(t, 2):
                options.setdefault(pair, []).append(t)
        pair = min(options, key=lambda x: (-len(options[x]), ",".join(map(str, x))))
        chosen = options[pair]
        other = sorted(next(v for v in t if v not in pair) for t in chosen)
        groups.append({"pair":list(pair), "third":other, "optional_if_two":pair in pairs})
        remaining.difference_update(chosen)
    derived = [tuple(sorted((*g["pair"], k))) for g in groups for k in g["third"]]
    assert len(groups) == 52 and len(derived) == len(set(derived)) == 554 and set(derived) == triples
    assert {tuple(g["pair"]) for g in groups if g["optional_if_two"]} == pairs
    # If any extension of a special pair was assigned elsewhere, the disjunction
    # is still sufficient, but our frozen grouping happens to partition them exactly.
    for g in groups:
        if g["optional_if_two"]:
            pair = set(g["pair"])
            assert {next(iter(set(t) - pair)) for t in triples if pair <= set(t)} == set(g["third"])
    return groups, set().union(*map(set, filtered))


def selector_clauses(groups, eligible):
    clauses = []
    last = 8517
    # The original q3443 counter variable IDs are bound by its frozen CNF hash.
    # Widths 3,4,4,3 over 256 cells give final NW and SE threshold-three bits.
    for rotate, three in ((False, 4933+256*3), (True, 4933+256*(3+4+4+3))):
        def hole(p):
            r,c = divmod(p,64)
            if rotate:
                r,c = 32-r,32-c
            return 3845+33*r+c
        starts = range(last+1,last+1+len(groups))
        clauses.append(list(starts))
        for selector, group in zip(starts,groups):
            a,b=group["pair"]
            clauses.extend([[-selector,hole(a)],[-selector,hole(b)]])
            clause=[-selector]
            if group["optional_if_two"]:
                clause.append(-three)
            clauses.append(clause+[hole(k) for k in group["third"]])
        for r in range(16):
            for c in range(16):
                p=64*r+c
                if p not in eligible:
                    clauses.append([-hole(p)])
        last += len(groups)
    return last, clauses


def strengthen(base_bytes, catalogue):
    assert hashlib.sha256(base_bytes).hexdigest() == "ce4cffc3a2d77e46002d0417c7e07f8d5877513202560a7bcb32ce7405187288"
    header, body = base_bytes.split(b"\n", 1)
    assert header == b"p cnf 8517 199648" and body.endswith(b"\n")
    groups,eligible=group_table(catalogue)
    last,added=selector_clauses(groups,eligible)
    assert last == 8621 and len(added)==398 and len(eligible)==214
    out=f"p cnf {last} {199648+len(added)}\n".encode()+body
    out+="".join(" ".join(map(str,c))+" 0\n" for c in added).encode("ascii")
    return out,groups
