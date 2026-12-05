"""Maximize the compatible portion of one cyclic orbit, with nine complete orbits fixed."""
from itertools import combinations
from pathlib import Path
import sys

from build import develop, read_blocks, write_rows
from neighborhood import residual


def add_last(base):
    core=develop(base[:-1]); last=develop(base[-1:]); sets=[set(b) for b in core]
    assert all(len(a&b)<=1 for a,b in combinations(sets,2))
    allowed=[i for i,row in enumerate(last) if all(len(set(row)&b)<=1 for b in sets)]
    restricted=[(i,j) for i,j in combinations(allowed,2) if len(set(last[i])&set(last[j]))>1]
    for n in range(len(allowed),-1,-1):
        for selection in combinations(allowed,n):
            if any(i in selection and j in selection for i,j in restricted):continue
            candidate=core+[last[i] for i in selection]
            options=list(residual(candidate))
            while options:
                b=min(options,key=lambda row:sum(len(set(row)&set(other))>1 for other in options))
                candidate.append(b)
                options=[x for x in options if len(set(x)&set(b))<=1]
            return candidate, selection, restricted
    raise AssertionError('empty subset should be feasible')

if __name__=='__main__':
    b,s,r=add_last(read_blocks(Path(sys.argv[1])))
    print('blocks',len(b),'last-orbit shifts',s,'forbidden shift pairs',r)
    write_rows(Path(sys.argv[2]),b)
