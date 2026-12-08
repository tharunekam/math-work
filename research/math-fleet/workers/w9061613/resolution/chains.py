"""Convert positive LRAT hints into explicit binary resolution chains."""

from pathlib import Path
import argparse
import json


def read_dimacs(path):
    rows = {}
    for line in path.read_text().splitlines():
        if line and line[0] not in "pc":
            literals = list(map(int, line.split()))
            assert literals.pop() == 0
            rows[len(rows) + 1] = set(literals)
    return rows


def derive(goal, hints, table):
    known = {-lit for lit in goal}
    units = []
    conflict = None
    for cid in hints:
        if cid <= 0:
            raise ValueError("expected positive RUP")
        if conflict is not None:
            continue
        clause = table[cid]
        assert not clause.intersection(known)
        free = [x for x in clause if -x not in known]
        if not free:
            conflict = cid
        else:
            assert len(free) == 1
            literal = free[0]
            units.append((literal, cid))
            known.add(literal)
    assert conflict is not None
    current = table[conflict].copy()
    parents = [conflict]
    for literal, reason in reversed(units):
        if -literal not in current:
            continue
        other = table[reason]
        assert literal in other
        assert [x for x in current if -x in other] == [-literal]
        current.remove(-literal)
        current.update(other - {literal})
        parents.append(reason)
    assert current <= goal
    return parents


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    initial = read_dimacs(args.cnf)
    clauses = dict(initial)
    chains = {}
    final = None
    with args.proof.open() as proof:
        for raw in proof:
            fields = raw.split()
            if not fields or fields[1] == "d":
                continue
            row = list(map(int, fields))
            zero = row.index(0)
            clause = set(row[1:zero])
            assert row[-1] == 0
            ident = row[0]
            chains[ident] = derive(clause, row[zero + 1:-1], clauses)
            clauses[ident] = clause
            if not clause:
                final = ident
    assert final is not None
    needed = {final}
    for ident in reversed(chains):
        if ident in needed:
            needed.update(chains[ident])
    originals = [i for i in initial if i in needed]
    additions = [i for i in chains if i in needed]
    order = originals + additions
    index = {old: new for new, old in enumerate(order)}
    pairs = []
    for old in order:
        pos, neg = 0, 0
        for lit in clauses[old]:
            bit = 1 << (abs(lit) - 1)
            if lit > 0:
                pos |= bit
            else:
                neg |= bit
        pairs.append([pos, neg])
    record = {"originals": originals, "clauses": pairs,
              "chains": [[index[j] for j in chains[i]] for i in additions]}
    args.out.write_text(json.dumps(record,separators=(",", ":")))
    print(json.dumps({"active_originals": len(originals), "derived": len(additions),
                      "chain_entries": sum(map(len, record["chains"])), "bytes": args.out.stat().st_size}))


if __name__ == "__main__":
    main()
