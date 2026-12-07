from functools import lru_cache

def paired_patterns(labels, side):
    """All maximal matchings of the adjacency path subject to the board's width."""
    ks=tuple(sorted(labels));choices=[]
    def step(i,items):
        if i==len(ks):
            # Exclude non-maximal matchings: two eligible adjacent original singles
            # can still be fused exactly when they would be consecutive here.
            for u,v in zip(items,items[1:]):
                if u>0 and v==u+1 and 2*v<=side:return
            if any(t<0 for t in items):choices.append(tuple(items))
            return
        k=ks[i]
        if i+1<len(ks) and ks[i+1]==k+1 and 2*(k+1)<=side:
            step(i+2,items+[-k-1])
        step(i+1,items+[k])
    step(0,[])
    return sorted(choices,key=lambda p:(len(p),p))

def interior_check(side,labels,tiles):
    from itertools import combinations
    if sorted(t[0] for t in tiles)!=sorted(labels): return False
    if sum(w*h for k,x,y,w,h in tiles)!=side*side: return False
    if not all(min(w,h)==k and abs(w-h)==1 and min(x,y)>=0 and x+w<=side and y+h<=side for k,x,y,w,h in tiles):
        return False
    return all(x+w<=X or X+W<=x or y+h<=Y or Y+H<=y for (_,x,y,w,h),(_,X,Y,W,H) in combinations(tiles,2))

def mixed_search(rows, run, budget, limit, writer=None):
    from collections import Counter
    hist=Counter();nodes=0;patterns=0;sizes=Counter()
    for row in rows:
        n=int(row['n']);m=int(row['mask']);s=int(row['side'])
        ks=[k for k in range(1,n+1) if m & (1<<(k-1))]
        seen=paired_patterns(ks,s)
        for bundle in seen[:limit]:
            out=run(s,budget,bundle)
            status,ct=out[0].split()
            patterns+=1;nodes+=int(ct);hist[status]+=1;sizes[len(bundle)]+=1
            event=dict(n=n,side=s,mask=str(m),anchors=row['anchors'],bundle=bundle,status=status,nodes=int(ct))
            if status=='WITNESS':
                tiles=[list(map(int,t.split())) for t in out[1:]]
                assert interior_check(s,ks,tiles)
                event['residual_tiles']=tiles
                if writer: writer(event)
                return dict(patterns=patterns,nodes=nodes,status=dict(hist),macro_orders=dict(sizes),witness=event)
            if writer:writer(event)
    return dict(patterns=patterns,nodes=nodes,status=dict(hist),macro_orders=dict(sizes))
