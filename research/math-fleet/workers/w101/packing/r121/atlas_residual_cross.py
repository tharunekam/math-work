"""Join exact integration-board inventories with independently sourced square anchors."""
from collections import Counter,defaultdict
from math import isqrt


def discover(atlas, required, low, high, max_left=24, max_anchors=5):
    # Every answer under consideration uses a specified square; typical
    # assigned boards already cover at least one third of the prefix.
    required=[m for m in set(required) if m.bit_length()<=high]
    area=defaultdict(list)
    for n in range(low,high+1):
        if n%4==1:continue
        total=n*(n+1)*(n+2)//3
        for s in range(0,min(257,isqrt(total)+1),2):area[total-s*s].append((n,s))
    sizes={m:s for m,(s,g) in atlas.items() if m.bit_length()<=high}
    cases={};complete={};levels=Counter()
    for anchor in required:
        compatible=[m for m in sizes if not m&anchor]
        path=[anchor]
        def visit(options,used,mass):
            levels[len(path)]+=1
            for n,s in area.get(mass,()):
                if used.bit_length()>n:continue
                left=((1<<n)-1)^used
                if not left:
                    if not s and len(path)>=2:
                        if n!=51 or sorted(sizes[p] for p in path)!=[126,176]:
                            complete.setdefault(n,tuple(path))
                elif (left.bit_count()<=max_left and left.bit_length()<s and
                      not(n==51 and sorted([s]+[sizes[p] for p in path])==[126,176])):
                    cases.setdefault((n,left),(s,tuple(path)))
            if len(path)>=max_anchors:return
            for i,m in enumerate(options):
                path.append(m)
                visit([v for v in options[i+1:] if not v&m],used|m,mass+sizes[m]**2)
                path.pop()
        visit(compatible,anchor,sizes[anchor]**2)
    return cases,complete,dict(levels)
