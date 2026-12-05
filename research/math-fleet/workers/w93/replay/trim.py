"""Identify the dependency closure of the final empty clause and replay every RUP hint."""
from pathlib import Path
from geometric_cnf import instance

def trim_lrat(path):
    variables, rows = instance()
    base = len(rows)
    learnt = {}
    for line in Path(path).read_text().splitlines():
        words = line.split()
        if not words or words[0] == "c" or words[1] == "d":
            continue
        nums = list(map(int, words))
        ident = nums[0]
        split = nums.index(0)
        assert ident > base and ident not in learnt and nums[-1] == 0
        clause, hints = nums[1:split], nums[split+1:-1]
        learnt[ident] = (clause, hints)
    final = next(i for i, (c, _) in learnt.items() if not c)
    keep = set()
    pending = [final]
    while pending:
        i = pending.pop()
        if i in keep:
            continue
        keep.add(i)
        if i > base:
            _, hints = learnt[i]
            assert hints and all(0 < j < i for j in hints), "non-RUP or forward reference"
            pending.extend(hints)
    selected = sorted(i for i in keep if i <= base)
    steps = sorted(i for i in keep if i > base)
    clauses = {i: list(rows[i-1][1]) for i in selected}
    proof = []
    for i in steps:
        claim, hints = learnt[i]
        falsified = set(claim)
        for j in hints:
            available = [lit for lit in clauses[j] if lit not in falsified]
            if not available:
                break
            assert len(available) == 1, (i, j, available)
            falsified.add(-available[0])
        else:
            raise ValueError(f"{i} failed to derive a conflict")
        clauses[i] = claim
        proof.append((i, claim, hints))
    return variables, rows, selected, proof

if __name__ == "__main__":
    import sys
    variables, rows, selected, proof = trim_lrat(sys.argv[1])
    print(f"used geometric clauses={len(selected)} learnt={len(proof)} hints={sum(len(s[2]) for s in proof)} learned literals={sum(len(s[1]) for s in proof)}")
