"""Enumerate abstract closed two-dimensional triangle families, up to isomorphism."""
import itertools
from collections import Counter, defaultdict

def canonical(faces):
    vertices = sorted(set().union(*faces))
    incident = {v: [t for t in faces if v in t] for v in vertices}
    pairs = Counter(e for f in faces for e in itertools.combinations(f, 2))
    def refine(colors):
        while True:
            keys = {v: (colors[v], tuple(sorted(tuple(sorted(colors[w] for w in t if w != v))
                        for t in incident[v])), tuple(sorted((colors[w], pairs[tuple(sorted((v,w)))])
                        for w in vertices if w != v))) for v in vertices}
            order = {k: i for i,k in enumerate(sorted(set(keys.values())))}
            fresh = {v: order[keys[v]] for v in vertices}
            if len(order) == len(set(colors.values())): return fresh
            colors = fresh
    face_set = set(faces)
    twins = set()
    for v,w in itertools.combinations(vertices,2):
        if all(tuple(sorted(w if x==v else v if x==w else x for x in t)) in face_set
               for t in faces):
            twins.add((v,w))
    def label(colors):
        colors=refine(colors)
        classes=defaultdict(list)
        for v,c in colors.items(): classes[c].append(v)
        unresolved=[(len(g),c,g) for c,g in classes.items() if len(g)>1]
        if not unresolved:
            return tuple(sorted(sum(1 << colors[v] for v in f) for f in faces))
        group=min(unresolved)[2]
        candidates=[]
        for v in sorted(group):
            if any((w,v) in twins for w in candidates): continue
            candidates.append(v)
        answer=None
        for v in candidates:
            successor=dict(colors)
            successor[v]=len(classes)
            code=label(successor)
            if answer is None or code<answer: answer=code
        return answer
    return label({v:len(incident[v]) for v in vertices})

def grow(limit):
    children = {((0,1,2),)}
    closed = {}
    for size in range(1,limit+1):
        nxt = {}
        for faces in children:
            v = 1 + max(max(t) for t in faces)
            deg = Counter(e for f in faces for e in itertools.combinations(f,2))
            deficit = [e for e,a in deg.items() if a==1]
            if not deficit:
                key=canonical(faces); closed[key]=size
            if size == limit or len(deficit) > (limit-size)*3: continue
            if deficit:
                e=deficit[0]
                added = [tuple(sorted((*e,x))) for x in range(min(limit,v+1)) if x not in e]
            else:
                added = [t for t in itertools.combinations(range(min(limit,v+3)),3)
                         if all(x in t for x in range(v,max(t)+1))]
            for t in added:
                if t in faces: continue
                fs=tuple(sorted((*faces,t)))
                edg = Counter(deg); edg.update(itertools.combinations(t,2))
                if sum(d==1 for d in edg.values())>3*(limit-size-1): continue
                k=canonical(fs)
                if k not in nxt: nxt[k]=fs
        print(size,len(children),len(closed),flush=True)
        children=nxt.values()
    return closed

if __name__ == "__main__":
    import sys, json
    ans=grow(int(sys.argv[1]))
    with open(sys.argv[2],"w") as f: json.dump(sorted(ans),f)
    print(Counter(ans.values()))
