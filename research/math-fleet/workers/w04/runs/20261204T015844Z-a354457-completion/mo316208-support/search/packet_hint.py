"""Build acyclic partial caps from translated copies of the checked bulk packet."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,random
from direct_cap import prepare
from three_bridge import PACKET,pole_table
from translated_cover import cycles

width,fixed,bulk,O,I=prepare()
roots=Path(__file__).resolve().parent
library=json.loads((roots/'wide104.tiles.json').read_text())
tiles=[tuple(map(tuple,row)) for row in library if all(a in O and b in I and O[a]!=I[b] for a,b in row)]
for phase in range(8):
    packets=[]
    for t in range(phase,190,8):
        es=[(t-a,t-b)for a,b in PACKET]
        if all(a in O and b in I and O[a]!=I[b]for a,b in es):packets.append((t,es))
    print(phase,[t for t,_ in packets])
    edges=[]
    for t,es in packets:
        test=bulk+fixed+edges+es
        if len(dict(test))!=len(test) or len({b for a,b in test})!=len(test) or cycles(test):continue
        edges+=es
    print(' initial arcs',len(edges))
