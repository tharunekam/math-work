"""Insert a verified coupled row and retain a neutral acyclic subset of an earlier cap."""
import argparse,json
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from paired_cap import geometry
from three_bridge import pole_table
from translated_sat import cycle_sets
p=argparse.ArgumentParser();p.add_argument('--input',required=True,type=Path);p.add_argument('--joint',required=True,type=Path);p.add_argument('--output',required=True,type=Path);a=p.parse_args()
_,prefix,bulk,O,I,menu=geometry(True,False);r=json.loads(a.input.read_text());center=r['center'];primary=menu[center,1,True];ordinary=defaultdict(list)
for x,y in r['hh_edges']:ordinary[x+y].append((x,y))
extra=list(map(tuple,r['optional_rows']));best=None
for idx,j in enumerate(json.loads(a.joint.read_text())):
    if center not in j['compatible_mandatory_centers']:continue
    joint=list(map(tuple,j['edges']));outs={x for x,y in joint};ins={y for x,y in joint}
    compatible=[k for k in extra if all(x not in outs and y not in ins for x,y in menu[k])]
    fs=[k for k in compatible if k[2]];rs=[k for k in compatible if not k[2]];n=min(len(fs),len(rs))
    for fw in combinations(fs,n):
        for rv in combinations(rs,n):
            opted=list(fw+rv);kept=prefix+primary+joint+[e for k in opted for e in menu[k]]
            if cycle_sets(bulk+kept):continue
            hh=[]
            for group in ordinary.values():
                if any(x in outs or y in ins for x,y in group)or cycle_sets(bulk+kept+hh+group):continue
                hh.extend(group)
            score=len(hh)+5*n+4
            if best is None or score>best['score']:
                assert not pole_table(kept+hh);best={'hh_count':len(hh),'hh_edges':hh,'center':center,'optional_rows':opted,'joint_ids':[idx],'joint_edges':joint,'score':score}
a.output.write_text(json.dumps(best)+'\n');print(best['score'],best['hh_count'],best['optional_rows'],best['joint_ids'])
