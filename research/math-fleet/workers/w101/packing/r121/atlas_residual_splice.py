"""Splice square tilings along matching, possibly stepped, lower frontiers."""
from collections import defaultdict
from hashlib import sha256


def new_atlas(atlas, limit, max_side=256):
    from balance import check_box
    words=[int.from_bytes(sha256(str(x).encode()).digest()[:8],'little') for x in range(max_side+1)]
    by_side=defaultdict(list)
    for m,(s,g) in atlas.items():
        if m.bit_length()<=limit and s<=max_side: by_side[s].append((m,g))
    stats=defaultdict(int)
    for s,seeds in sorted(by_side.items()):
        classes=defaultdict(list)
        sources=[]
        def admit(m,g):
            g=tuple(sorted(g,key=lambda t:(t[2],t[1],t[0])))
            n=len(g)
            if n>25:return
            src=len(sources);sources.append(g)
            parent=[];delta=[]
            for i,(k,x,y,w,h) in enumerate(g):
                parent.append(sum(1<<j for j,(_,X,Y,W,H) in enumerate(g[:i])
                                  if Y+H==y and max(x,X)<min(x+w,X+W)))
                delta.append(h*(words[x]-words[x+w]))
            # A bottom-closed set has exact skyline height equal to the sum
            # of the heights of its selected tiles over each x. Its jump
            # measure therefore has this additive hash. Every proposed splice
            # is checked with full integer coordinates afterwards.
            def walk(i,local,lower,code):
                if i==n:
                    if lower and lower!=m:
                        classes[code&((1<<64)-1)].append((lower,m^lower,src))
                    return
                walk(i+1,local,lower,code)
                if parent[i]&~local==0:
                    walk(i+1,local|(1<<i),lower|(1<<(g[i][0]-1)),code+delta[i])
            walk(0,0,0,0)
        for m,g in seeds:
            for transpose in (False,True):
                G=[(k,y,x,h,w) if transpose else (k,x,y,w,h) for k,x,y,w,h in g]
                for fx in (False,True):
                    for fy in (False,True):
                        admit(m,[(k,s-x-w if fx else x,s-y-h if fy else y,w,h) for k,x,y,w,h in G])
        stats['oriented_networks']+=len(sources)
        stats['profile_hash_classes']+=len(classes)
        for records in classes.values():
            stats['lower_ideals']+=len(records)
            if len(records)<2:continue
            ls={l:i for l,u,i in records};us={u:i for l,u,i in records}
            if len(ls)<2 or len(us)<2:continue
            for lower,i in ls.items():
                for upper,j in us.items():
                    m=lower|upper
                    if lower&upper or m in atlas:continue
                    g=([t for t in sources[i] if lower & (1<<(t[0]-1))]
                       +[t for t in sources[j] if upper & (1<<(t[0]-1))])
                    try:check_box(s,s,g)
                    except ValueError: # A hash collision is never accepted as a geometry.
                        stats['hash_collisions']+=1
                        continue
                    assert sum(1<<(t[0]-1) for t in g)==m and len(g)==m.bit_count()
                    atlas[m]=(s,g);stats['new_square_inventories']+=1
    return dict(stats)
