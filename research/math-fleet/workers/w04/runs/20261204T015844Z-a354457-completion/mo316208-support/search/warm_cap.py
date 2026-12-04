"""Extend interior P packets with random disjoint neutral HH tiles for a CP hint."""
import argparse,json,random,time
from pathlib import Path
from direct_cap import prepare
from packet_screen import packet
from three_bridge import pole_table
from translated_cover import cycles

P=argparse.ArgumentParser(description=__doc__);P.add_argument('--seconds',type=int,default=12);P.add_argument('--output',type=Path,required=True);args=P.parse_args()
base=Path(__file__).parent;C,fixed,bulk,O,I=prepare();tiles=[(tuple(map(tuple,t)),sum(1<<a for a,b in t),sum(1<<b for a,b in t)) for t in json.loads((base/'wide104.tiles.json').read_text()) if all(a in O and b in I and O[a]!=I[b]for a,b in t)];eligible=[t for t in range(190)if all(a in O and b in I for a,b in packet(t))];rng=random.Random(104);best=[];start=time.monotonic();iteration=0
while time.monotonic()-start<args.seconds:
    phase=iteration%8;iteration+=1;chosen=[e for t in eligible if t%8==phase and rng.random()<.90 for e in packet(t)];
    if not chosen or cycles(fixed+bulk+chosen):continue
    ou=sum(1<<a for a,b in chosen);inc=sum(1<<b for a,b in chosen)
    rng.shuffle(tiles)
    for tile,om,im in tiles:
        if ou&om or inc&im:continue
        if cycles(fixed+bulk+chosen+list(tile)):continue
        ou|=om;inc|=im;chosen+=tile
    if len(chosen)>len(best):
        best=chosen
        assert not pole_table(chosen)
        args.output.write_text(json.dumps({'hh_count':len(best),'hh_edges':best,'iteration':iteration,'phase':phase})+'\n');print(iteration,len(best),flush=True)
