"""Measure a hint-free kernel replay by bit-parallel unit propagation.

Each bit position is a clause ID. Five integer bitplanes represent the number
of currently non-false literals in all clauses simultaneously. A propagation
subtracts one on the bitset of clauses containing the new false literal.
"""
import sys
from pathlib import Path
from time import monotonic
from assemble import read_certificate


def prepare(rows, atoms):
    members = [0] * atoms
    counts = [0] * max(map(len,rows)).bit_length()
    for j,row in enumerate(rows):
        assert len(set(row)) == len(row)
        bit=1 << j
        for k in row:
            members[k] |= bit
        for k in range(len(counts)):
            if len(row) >> k & 1:
                counts[k] |= bit
    return members,counts


def replay(rows, members, initial_counts, j):
    live = (1 << j)-1
    planes = initial_counts.copy()
    false = 0
    def assign(lit):
        nonlocal live,false
        if false >> lit & 1:
            return
        false |= 1 << lit
        live &= ~members[lit ^ 1]
        borrow = members[lit] & live
        for k,bits in enumerate(planes):
            planes[k] ^= borrow
            borrow &= ~bits
    for lit in rows[j]:
        assign(lit)
    for steps in range(len(members)+1):
        candidates = live
        for bits in planes[1:]:
            candidates &= ~bits
        conflict = candidates & ~planes[0]
        if conflict:
            return steps
        assert candidates, j
        chosen=candidates.bit_length()-1
        unit=[lit for lit in rows[chosen] if not (false >> lit & 1)]
        assert len(unit)==1,(j,steps,chosen,unit)
        assign(unit[0]^1)
    raise ValueError(("no contradiction",j))


if __name__ == "__main__":
    var,rows,hints=read_certificate(Path(sys.argv[1]))
    m,c=prepare(rows,2*len(var)); n=len(rows)-len(hints)
    t=monotonic()
    out=[replay(rows,m,c,j) for j in range(n,len(rows),int(sys.argv[2]) if len(sys.argv)>2 else 1)]
    print(len(out),sum(out),max(out),monotonic()-t,flush=True)
