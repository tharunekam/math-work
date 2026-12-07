"""Collect all deficient pair IDs and check the per-skeleton accounting in independent baseline runs."""
from collections import defaultdict
import sys
from pathlib import Path
def collect(files):
    covered={}
    for file in files:
        pending=defaultdict(set)
        for ln in Path(file).read_text().splitlines():
            s=ln.split()
            if not s:continue
            if s[0]=='remaining':
                idx,i,j=map(int,s[1:])
                assert 0<=idx<823 and 0<=i<j<18
                assert (i,j) not in pending[idx];pending[idx].add((i,j))
            elif s[0]=='summary':
                idx,closed=map(int,s[1:3])
                vals=frozenset(pending.pop(idx,()))
                assert 0<=idx<823 and closed+len(vals)==153
                assert idx not in covered or vals==covered[idx]
                covered[idx]=vals
    return covered
if __name__=='__main__':
    dest,*sources=sys.argv[1:]
    covered=collect(sources)
    Path(dest).write_text(''.join(f'{n} {i} {j}\n' for n,v in sorted(covered.items())for i,j in sorted(v)))
    print(len(covered),sum(map(len,covered.values())))
