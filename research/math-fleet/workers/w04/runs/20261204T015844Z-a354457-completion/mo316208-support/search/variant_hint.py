"""Make a feasible neutral HH starting assignment for a different bridge prefix."""
from collections import defaultdict
from pathlib import Path
import argparse,json,random,time
from direct_cap import prepare,BRIDGES
from three_bridge import PACKET,pole_table
from translated_sat import cycle_sets

p=argparse.ArgumentParser(description=__doc__);p.add_argument('--variant',required=True,choices=BRIDGES);p.add_argument('--seconds',type=int,default=15);p.add_argument('--output',required=True,type=Path);p.add_argument('--source',type=int);p.add_argument('--sink',type=int);a=p.parse_args();C,f,b,O,I=prepare(a.variant);known=b+f
if a.source is not None:I.pop(a.source)
if a.sink is not None:O.pop(a.sink)
base=Path(__file__).parent;rows=json.loads((base/'wide104.tiles.json').read_text());tiles=[]
for row in rows:
    t=list(map(tuple,row))
    if all(v in O and w in I for v,w in t) and not cycle_sets(known+t):tiles.append((t,{v for v,w in t},{w for v,w in t}))
packets=[]
for u in range(190):
    group=[(u-v,u-w) for v,w in PACKET]
    if all(v in O and w in I for v,w in group) and not cycle_sets(known+group):packets.append((u,group))
randomizer=random.Random(116);start=time.monotonic();best=-1;iteration=0
sources=[base/'C181-target-lns/best.json',base/'C181-prime-opt.incumbent.json',base/'C181-pole-lns/best.json'];seedrows=[json.loads(s.read_text())['hh_edges'] for s in sources if s.exists()]
while time.monotonic()-start<a.seconds:
    iteration+=1;phase=iteration%8;based=[]
    if iteration%3:
        based=[es for center,es in packets if center%8==phase and randomizer.random()<.85]
    else:
        groups=defaultdict(list)
        for v,w in randomizer.choice(seedrows):groups[v+w].append((v,w))
        based=[es for es in groups.values() if all(v in O and w in I for v,w in es) and randomizer.random()<.87]
    chosen=[];out=set();ins=set()
    for es in based:
        if any(v in out or w in ins for v,w in es) or cycle_sets(known+chosen+es):continue
        chosen+=es;out.update(v for v,w in es);ins.update(w for v,w in es)
    randomizer.shuffle(tiles)
    for t,ot,it in tiles:
        if ot&out or it&ins or cycle_sets(known+chosen+t):continue
        chosen+=t;out.update(ot);ins.update(it)
    if len(chosen)>best:
        best=len(chosen);assert not pole_table(chosen);a.output.write_text(json.dumps({'variant':a.variant,'hh_count':best,'hh_edges':chosen})+'\n');print(best,flush=True)
