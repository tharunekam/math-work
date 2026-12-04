"""One-edge color changes of the 226 known ten-point patterns.

This is a discovery search, not an enumeration of all ten-point patterns.
"""
from pathlib import Path
import json, sys
from itertools import combinations

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'ten_point_cores'))
from refine_patterns import matrix

rows=json.loads((HERE.parent/'ten_point_cores/reconstructed.json').read_text())
pairs=list(combinations(range(10),2));seen=set();output=[]
for row_index,row in enumerate(rows):
    M=matrix(row);cs=sorted({M[i][j] for i,j in pairs});lut={c:i for i,c in enumerate(cs)}
    word=[lut[M[i][j]] for i,j in pairs]
    for edge,(a,b) in enumerate(pairs):
        for c in range(min(len(cs)+1,6)):
            if c==word[edge]:continue
            w=word.copy();w[edge]=c
            remap={};w=[remap.setdefault(t,len(remap)) for t in w]
            text=''.join(map(str,w))
            if text in seen:continue
            seen.add(text);output.append((text,row_index,edge,c))
(HERE/'one_edge_input.txt').write_text(''.join(f'{w} {r} {e} {c}\n' for w,r,e,c in output))
print(json.dumps({'known_rows':len(rows),'rooted_perturbations':len(output)}))
