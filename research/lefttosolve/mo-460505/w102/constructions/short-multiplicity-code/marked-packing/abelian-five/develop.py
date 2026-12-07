"""Develop the 21 representative sets to 72 literal sorted physical blocks each."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from count import Group,MODS
here=Path(__file__).resolve().parent
def main():
    instances=[]
    for m in MODS:
        g=Group(m)
        k='x'.join(map(str,m))
        raw=json.loads((here/f'classes-{k}.json').read_bytes())
        for r in raw['classes']:
            planes=sorted({tuple(sorted(g.table[x][y] for x in b)) for y in range(32)
                           for b in r['coset_subgroups']+r['full_bases']})
            assert len(planes)==72
            assert len({a for t in planes for a in combinations(t,2)})==432
            assert Counter(x for t in planes for x in t)==Counter({x:9 for x in range(32)})
            instances.append({'group':k,'id':r['id'],'orbit_size':r['labelled_orbit_size'],'blocks':planes})
    (here/'representative-blocks.json').write_text(json.dumps(instances,separators=(',',':'))+'\n')
if __name__=='__main__':main()
