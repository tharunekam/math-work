"""Exhaust all subsets and ordinary line-direction sets on a three by three grid."""
import itertools
import json
from pathlib import Path

directions=[(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1)]
grid=[(k%3,k//3) for k in range(9)]
covered=matching=maximal=tight=0
for mask in range(512):
    points=[v for i,v in enumerate(grid) if mask & (1<<i)]
    edges=[]
    for a,b in itertools.combinations(range(len(points)),2):
        dx=points[a][0]-points[b][0]
        dy=points[a][1]-points[b][1]
        direction=next(i for i,(x,y) in enumerate(directions) if x*dy==y*dx)
        edges.append((a,b,dx*dx+dy*dy,direction))
    for selected in range(1,256):
        in_union=[edge for edge in edges if selected & (1<<edge[3])]
        maximum=max((edge[2] for edge in in_union),default=0)
        for length in {edge[2] for edge in edges}:
            same=[edge for edge in edges if edge[2]==length]
            if any(not selected & (1<<direction) for a,b,d,direction in same):
                continue
            covered+=1
            labels=[(x,i) for a,b,d,i in same for x in (a,b)]
            unique=len(set(labels))==len(labels)
            if length==maximum:
                assert unique
                maximal+=1
            if unique:
                matching+=1
                assert len(labels) <= selected.bit_count()*len(points)
                tight+=len(labels)==selected.bit_count()*len(points)
result=dict(grid="{0,1,2}^2",point_subsets=512,nonempty_direction_unions=255,
            direction_representatives=list(map(list,directions)),covered_length_cases=covered,
            without_opposite_cases=matching,positive_maximal_length_cases=maximal,tight_cases=tight)
receipt=Path(__file__).resolve().parent.parent/"receipts"/"maximal-length-directions-grid.json"
assert json.loads(receipt.read_bytes())==result
print(json.dumps(result,indent=2))
