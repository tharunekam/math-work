"""Capacities of residual cells and distinct physical corners of a skyline."""

from line_covers import maximal_boxes


def size_histogram(boards, ceiling):
    """Count cells by the largest k geometrically able to cover the cell."""
    bins=[0]*(ceiling+1)
    for columns in boards:
        side=len(columns)
        boxes=[]
        for left,right,height in maximal_boxes(columns,0,side):
            width=right-left
            cap=min(width,height)-(width==height)
            boxes.append((min(cap,ceiling),left,right,height))
        covered=[0]*side
        for cap,left,right,height in sorted(boxes,reverse=True):
            for x in range(left,right):
                if covered[x]<height:
                    bins[cap]+=height-covered[x]
                    covered[x]=height
        assert sum(covered)==sum(side-y for y in columns)
    return bins


def size_obstruction(boards,labels):
    bins=size_histogram(boards,max(labels,default=0))
    demand=available=0
    for k,cells in enumerate(bins):
        demand+=cells
        if k in labels:
            available+=k*(k+1)
        if demand>available:
            return dict(maximum_label=k,demand=demand,available=available)
    return None


def corner_obstruction(boards,firsts,labels):
    """A tile narrower and shorter than a board covers at most one corner."""
    limits=[]
    max_label=max(labels,default=0)
    for b,(cols,first) in enumerate(zip(boards,firsts)):
        side=len(cols)
        if max_label+1>=side:
            # This board may admit pieces spanning more than one corner.
            continue
        for x0,left in ((0,True),(side-1,False)):
            for top in (False,True):
                if cols[x0]>(side-1 if top else 0):
                    continue
                cap=0
                for k in range(1,min(max_label,first or max_label)+1):
                    for w,h in ((k,k+1),(k+1,k)):
                        x=0 if left else side-w
                        y=side-h if top else 0
                        if max(cols[x:x+w])<=y:
                            cap=k
                            break
                    else:
                        break  # Both anchored rectangles only grow with k.
                limits.append((cap,b,x0,side-1 if top else 0))
    remaining=sorted(labels)
    for index,(cap,board,x,y) in enumerate(sorted(limits)):
        if index>=len(remaining) or remaining[index]>cap:
            return dict(limit=cap,needed=index+1,available=sum(k<=cap for k in remaining),
                        board=board,x=x,y=y)
    return None


def self_test():
    import itertools
    s=4
    for cols in itertools.product(range(s+1),repeat=s):
        direct={(x,y):0 for x in range(s) for y in range(cols[x],s)}
        for k in (1,2,3):
            for w,h in ((k,k+1),(k+1,k)):
                for x0 in range(s-w+1):
                    for y0 in range(s-h+1):
                        if all(cols[x]<=y0 for x in range(x0,x0+w)):
                            for x in range(x0,x0+w):
                                for y in range(y0,y0+h):
                                    direct[x,y]=k
        assert size_histogram([cols],3)==[sum(v==k for v in direct.values()) for k in range(4)]
    for k in range(1,4):
        cols=[k]*(k+1)+[0]*(126-k-1)
        why=corner_obstruction([cols,[0]*176],[k,0],set(range(1,52))-{k})
        assert why and why["available"]<why["needed"]
    assert corner_obstruction([[0]*16],[0],{2,3,4,5,6,7,9}) is None


if __name__=="__main__":
    self_test()
    print("All 625 cell-capacity histograms and first-corner classes 1, 2, 3 verified.")
