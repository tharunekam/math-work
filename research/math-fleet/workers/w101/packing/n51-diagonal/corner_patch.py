"""Enumerate feasible sets of small labels in a corner patch of an oblong tiling."""
import argparse
import hashlib
import json


def corner_masks(side, first, maxpieces=None, allowed_labels=None):
    small=range(side-1,0,-1) if allowed_labels is None else sorted((k for k in allowed_labels if k<side),reverse=True)
    allow_large=allowed_labels is None or any(k>=side for k in allowed_labels)
    # In a side by side patch based at a physical square corner, every tile
    # of label >= side that meets the patch contains its opposite cell. Its
    # clipped intersection is therefore a single upper-right quadrant.
    families=[]
    seen=set()
    nodes=0
    def dfs(heights,mask,large):
        nonlocal nodes
        nodes+=1
        if any(mask & a == a for a in families):
            return
        state=(heights,mask,large)
        if state in seen:
            return
        seen.add(state)
        y=min(heights)
        if y==side:
            families[:]=[a for a in families if a & mask !=mask]
            families.append(mask)
            return
        x=heights.index(y)
        end=x+1
        while end<side and heights[end]==y:
            end+=1
        if mask and not large and end==side and allow_large:
            dfs(heights[:x]+(side,)*(side-x),mask,True)
        if maxpieces is not None and mask.bit_count()>=maxpieces:
            return
        labels=(first,) if not mask else small
        for k in labels:
            bit=1<<(k-1)
            if mask&bit:continue
            for w,h in ((k+1,k),(k,k+1)):
                if not mask and w<h:continue
                width=min(w,side-x)
                if x+width>end:continue
                top=min(y+h,side)
                dfs(heights[:x]+(top,)*width+heights[x+width:],mask|bit,large)
    dfs((0,)*side,0,False)
    return sorted(families,key=lambda m:(m.bit_count(),m)),nodes


def matching(choices, bound, patches):
    rows=[]
    for k, masks in choices.items():
        if k<=bound:
            rows.extend((m,k) for m in masks)
    rows.sort(key=lambda pair:(pair[0].bit_count(),pair[0]))
    antichain=[]
    for mask,k in rows:
        if not any(mask & other == other for other,_ in antichain):
            antichain.append((mask,k))
    reachable={0:()}
    for _ in range(patches):
        new={}
        for used,picks in reachable.items():
            for mask,k in antichain:
                if not used & mask:
                    new[used|mask]=picks+((k,mask),)
        reachable=new
        if not reachable:return None
    return next(iter(reachable.values()))

def min_bound(choices,patches):
    high=max(choices)
    if not matching(choices,high,patches):return None
    low=0
    while high>low+1:
        middle=(high+low)//2
        if matching(choices,middle,patches):high=middle
        else:low=middle
    return high,matching(choices,high,patches)


def audit(side, patches):
    if not (side>=3 and patches in (4,8)):
        raise ValueError("expected side >= 3 and either four or eight corners")
    # At most one patch can use a single small label. Such a singleton must
    # span the patch in one direction and can only be label side-1.
    # All other patches need two labels. This is an upper bound on the
    # allowed cardinality of one patch in any globally disjoint selection.
    limit=None if patches==4 else max(0,side-1-(2*(patches-1)-1))
    choices={}
    nodes=0
    for k in range(1,side):
        masks,visits=corner_masks(side,k,limit)
        nodes+=visits
        choices[k]=masks
    raw=json.dumps(choices,sort_keys=True,separators=(",",":")).encode()
    first=min_bound(choices,patches)
    return dict(side=side,patches=patches,small_labels=list(range(1,side)),
                maxpieces=limit,visited_nodes=nodes,
                minimal_inventory_counts={k:len(v) for k,v in choices.items()},
                inventories_sha256=hashlib.sha256(raw).hexdigest(),
                largest_excluded_corner_bound=side-1 if first is None else first[0]-1,
                first_relaxed_matching=first)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("side",type=int)
    p.add_argument("patches",type=int,choices=(4,8))
    args=p.parse_args()
    print(json.dumps(audit(args.side,args.patches),indent=2))
