"""Independently test directed fibre edges with explicit forbidden differences."""
from functools import lru_cache
from itertools import product
import json
from shapes import generate

@lru_cache(None)
def shifts(a,b):
    base=[(y-x)%22 for x in a for y in b]
    if len(set(base))!=len(base):return ()
    answers=set()
    for t in range(22):
        moved={(x+t)%22 for x in base}
        if not moved & {0,11}:answers.add(sum(1<<x for x in moved))
    return tuple(sorted(answers))

def compatible(x,y):
    choices=[shifts(x[:4],(0,y[4]))]
    choices.extend(shifts((0,x[j]),(0,y[j])) for j in [5,6,7])
    choices.sort(key=len)
    if not choices[0]:return False
    last=set(choices[-1]);target=(1<<22)-1-(1<<11)-1
    for a in choices[0]:
        for b in choices[1]:
            if a&b:continue
            ab=a|b
            for c in choices[2]:
                if not ab&c and (target^(ab|c)) in last:return True
    return False

def main():
    shapes,actions,normalize=generate()
    classes=[actions[g][i] for i,g in enumerate(normalize)]
    reduced={r:{i for i,t in enumerate(shapes) if compatible(shapes[r],t)} for r in sorted(set(classes))}
    edges=[]
    for x,r in enumerate(classes):
        g=actions[normalize[x]]
        edges.append({y for y in range(len(shapes)) if g[y] in reduced[r]})
    triangles=sum(1 for x in range(len(shapes)) for y in edges[x] for z in edges[y] if x in edges[z])
    print(json.dumps(dict(shapes=len(shapes),canonical_first_classes=len(reduced),
                          directed_edges=sum(map(len,edges)),all_directed_closed_walks_of_length_three=triangles)))
if __name__=='__main__':main()
