"""Independent row-major cell-board verifier for the relaxed corner patches."""

def grid_families(side, first, maxpieces=None, allowed_labels=None):
    small=range(1,side) if allowed_labels is None else sorted(k for k in allowed_labels if k<side)
    allow_large=allowed_labels is None or any(k>=side for k in allowed_labels)
    n=side*side
    full=(1<<n)-1
    def rect(x,y,w,h):
        row=(1<<min(w,side-x))-1
        return sum(row<<(x+j*side) for j in range(y,min(side,y+h)))
    table=[]
    for p in range(n):
        x,y=p%side,p//side
        tiles=[(k,rect(x,y,w,h)) for k in small for w,h in ((k+1,k),(k,k+1))
               if p or (k==first and w>=h)]
        table.append((rect(x,y,side,side),tiles))
    states=set()
    masks=set()
    def fill(cells,used,quadrant):
        if cells==full:
            masks.add(used)
            return
        key=(cells,used,quadrant)
        if key in states:return
        states.add(key)
        empty=full^cells
        p=(empty & -empty).bit_length()-1
        large,tiles=table[p]
        if used and not quadrant and allow_large and not (cells & large):
            fill(cells|large,used,True)
        if maxpieces is not None and used.bit_count()>=maxpieces:
            return
        for k,shape in tiles:
            bit=1<<(k-1)
            if not cells&shape and not used&bit:
                fill(cells|shape,used|bit,quadrant)
    fill(0,0,False)
    minimal=[]
    for mask in sorted(masks,key=lambda m:(m.bit_count(),m)):
        if not any(mask & a == a for a in minimal):
            minimal.append(mask)
    return minimal,len(states),len(masks)


def disjoint_by_label(choices,bound,patches,side):
    from functools import cache
    masks={m for k,f in choices.items() if k<=bound for m in f}
    by_label=[[m for m in masks if m & (1<<i)] for i in range(side-1)]
    singleton=[m for m in masks if m.bit_count()==1]
    assert len(singleton)<=1
    @cache
    def select(available,count):
        if not count:return True
        min_pieces=2*count-int(bool(singleton and singleton[0]&available))
        if available.bit_count()<min_pieces:return False
        bit=available&-available
        for mask in by_label[bit.bit_length()-1]:
            if mask & available == mask and select(available^mask,count-1):
                return True
        return select(available^bit,count)
    return select((1<<(side-1))-1,patches)


def validate(side,patches):
    from corner_patch import audit
    import json,hashlib
    reference=audit(side,patches)
    limit=reference["maxpieces"]
    choices={}
    visited=total=0
    for k in range(1,side):
        masks,n,full=grid_families(side,k,limit)
        choices[k]=masks
        visited+=n
        total+=full
    digest=hashlib.sha256(json.dumps(choices,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    assert digest==reference["inventories_sha256"]
    cutoff=reference["largest_excluded_corner_bound"]
    assert not disjoint_by_label(choices,cutoff,patches,side)
    if cutoff+1 < side:
        assert disjoint_by_label(choices,cutoff+1,patches,side)
    reference.update(independent_states=visited,independent_finished_inventories=total,
                     independent_minimal_inventory_sha256=digest,
                     independent_disjoint_matching_agrees=True)
    return reference


if __name__=="__main__":
    import argparse,json
    p=argparse.ArgumentParser()
    p.add_argument("side",type=int)
    p.add_argument("patches",type=int,choices=(4,8))
    args=p.parse_args()
    print(json.dumps(validate(args.side,args.patches),indent=2))
