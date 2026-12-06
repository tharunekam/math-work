import itertools
from collections import Counter

def put_key(rows, m):
    best = None
    types = sorted(set(rows))
    for order in itertools.permutations(range(m)):
        remap = [sum(1<<order[i] for i in range(m) if r & 1<<i) for r in types]
        mapping = dict(zip(types, remap))
        image=tuple(sorted(mapping[r] for r in rows))
        if best is None or image<best: best=image
    return best

def all_shapes():
    layer = {()}
    layers=[]
    for m in range(1,6):
        new = set()
        for shape in layer:
            vertices=Counter(shape); vertices[0]=16-len(shape)
            for choice in itertools.combinations_with_replacement(sorted(vertices),3):
                counts=Counter(choice)
                if any(n>vertices[k] for k,n in counts.items()) or choice[0]&choice[1]&choice[2]:continue
                updated=vertices.copy()
                for k,n in counts.items():
                    updated[k]-=n
                    updated[k|1<<(m-1)]+=n
                updated.pop(0,None)
                key=tuple(sorted(updated.elements()))
                new.add(key)
        layer={put_key(x,m) for x in new}
        layers.append(len(layer))
    assert layers==[1,3,12,66,445],layers
    return sorted(layer)
if __name__=='__main__':
    shapes=all_shapes()
    for shape in shapes:
        print(*shape, *([0]*(16-len(shape))))
