"""Partition the exact Boolean cube at each recorded DFS frontier."""
from pathlib import Path
import json
from fractions import Fraction
root=Path(__file__).resolve().parent
events=[]
for row in (root/'frontier-120.log').read_text().splitlines():
    if not row.startswith('current_path '): continue
    path=[tuple(map(int,x.split(':'))) for x in row.split()[1:]]
    # A second branch has a previously exhausted sibling. A first branch has an unexplored sibling.
    exhausted=[]; pending=[]; active=[]
    for v,second in path:
        sibling=active+[-v]
        (exhausted if second else pending).append(sibling)
        active.append(v)
    pending.append(active)
    def weight(cubes): return sum((Fraction(1,2**len(c)) for c in cubes),Fraction())
    assert weight(exhausted)+weight(pending)==1
    events.append({'depth':len(path),'completed_sibling_cubes':exhausted,'pending_cubes':pending,
                   'completed_dyadic_mass':str(weight(exhausted))})
(root/'frontier.json').write_text(json.dumps({'warning':'Search-status checkpoint, not a proof certificate for the exhausted siblings. Dyadic mass is unrelated to remaining CPU.', 'samples':events},indent=2)+'\n')
print('last',len(events[-1]['completed_sibling_cubes']),'completed sibling cubes,',len(events[-1]['pending_cubes']),'pending cubes, measure',events[-1]['completed_dyadic_mass'])
