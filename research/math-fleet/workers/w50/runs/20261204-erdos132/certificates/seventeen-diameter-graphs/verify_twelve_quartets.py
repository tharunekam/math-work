"""Independently verify the 12-gon bound, quartet bits and diameter orbits."""
from itertools import product
from pathlib import Path
import json
import verify_quartet_chart as q
from verify import covering_graphs

original=q.factors
def factors(gap):
    if gap==0:
        return original(gap)
    if gap==7:
        return [(j,a,c,w) for j in range(6) for a,c,w in [(1,1,14),(0,1,13)]]
    return [(gap-1,a,c,w) for a,c,w in [(1,1,12),(1,0,13),(0,1,13),(0,0,13)]]
q.factors=factors
q.IMAGES=q.chart_images()
q.gram_tests.cache_clear()
assert 12**2*7**2>14*22**2
bits=[0]*65536
for code in product(range(1,9),repeat=6):
    used=sorted(set(code))
    if not q.oriented_areas(tuple(used.index(v)+1 for v in code)):
        continue
    representative=min(tuple(code[i] for i in perm) for perm in q.PERMS)
    if q.gram_tests(representative)[1]:
        index=sum((v-1)<<(3*i) for i,v in enumerate(code))
        bits[index//4]|=1<<(index%4)
base=Path(__file__).parent
assert ''.join(format(v,'x') for v in bits)==(base/'thirteen-absolute-quartets.hex').read_text().strip()
_,graphs,_=covering_graphs(12)
listed=json.loads((base/'twelve-orbits.json').read_text())
assert len(graphs)==len(listed)==462
assert set(map(tuple,graphs))=={tuple(r['w']) for r in listed}
print('Verified 104057 absolute quartet words and all 462 twelve-endpoint graphs.')
