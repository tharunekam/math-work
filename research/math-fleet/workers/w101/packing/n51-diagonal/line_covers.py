"""Necessary horizontal and vertical line-cover inventories of a skyline packing."""

def maximal_boxes(columns, left, right):
    """Emit skyline histogram boxes, including a box containing any feasible tile."""
    side = len(columns)
    stack = []
    for x in range(left,right+1):
        height = side-columns[x] if x<right else 0
        start = x
        while stack and stack[-1][1] > height:
            leftmost, h = stack.pop()
            yield leftmost,x,h
            start = leftmost
        if height and (not stack or stack[-1][1] < height):
            stack.append((start,height))


def cover_exists(labels, length, short_limit, long_limit):
    """Cover a line by k or k+1 restricted to the corresponding fit limits."""
    bits = 1
    for k in labels:
        old = bits
        if k <= short_limit:
            bits |= old << k
        if k <= long_limit:
            bits |= old << (k+1)
        if (bits >> length) & 1:
            return True
    return length == 0


def line_obstruction(boards,labels):
    labels = sorted(labels)
    for board,columns in enumerate(boards):
        side = len(columns)
        seen = set()
        def missing(direction, coordinate, start, length, short, long):
            key = length,short,long
            if key in seen:
                return None
            seen.add(key)
            if cover_exists(labels,length,short,long):
                return None
            return dict(board=board,direction=direction,coordinate=coordinate,start=start,
                        length=length,short_label_limit=short,long_label_limit=long)
        # Any horizontal row has the same free intervals as the last row
        # at which some new columns opened.
        for y in sorted(set(columns)-{side}):
            x = 0
            while x < side:
                if columns[x]>y:
                    x+=1
                    continue
                start=x
                while x < side and columns[x]<=y:
                    x+=1
                short=long=0
                for l,r,h in maximal_boxes(columns,start,x):
                    short=max(short,min(r-l,h-1))
                    long=max(long,min(r-l-1,h))
                why=missing("row",y,start,x-start,short,long)
                if why:
                    return why
        # Any feasible rectangle covering column x sits inside a histogram box
        # containing x. Rotate the two orientation limits when counting heights.
        short=[0]*side
        long=[0]*side
        for l,r,h in maximal_boxes(columns,0,side):
            a,b=min(r-l-1,h),min(r-l,h-1)
            for x in range(l,r):
                short[x]=max(short[x],a)
                long[x]=max(long[x],b)
        for x,h in enumerate(columns):
            if h<side:
                why=missing("column",x,h,side-h,short[x],long[x])
                if why:
                    return why
    return None


def self_test():
    from itertools import product
    # Direct placement enumeration makes no histogram or monotonicity assumption.
    side = 4
    for columns in product(range(side+1),repeat=side):
        placements = []
        for k in (1,2,3):
            for w,h in ((k,k+1),(k+1,k)):
                for x in range(side-w+1):
                    for y in range(side-h+1):
                        if all(columns[j]<=y for j in range(x,x+w)):
                            placements.append((k,x,y,w,h))
        segments = []
        for horizontal in (True,False):
            for r in range(side):
                free = [(columns[p]<=r if horizontal else columns[r]<=p)
                        for p in range(side)]
                p=0
                while p<side:
                    if not free[p]:
                        p+=1
                        continue
                    lo=p
                    while p<side and free[p]:
                        p+=1
                    sizes={k:set() for k in (1,2,3)}
                    for k,x,y,w,h in placements:
                        if horizontal and y<=r<y+h and lo<=x<x+w<=p:
                            sizes[k].add(w)
                        if not horizontal and x<=r<x+w and lo<=y<y+h<=p:
                            sizes[k].add(h)
                    segments.append((p-lo,sizes))
        for mask in range(8):
            labels=[k for k in (1,2,3) if mask & (1<<(k-1))]
            expected=True
            for length,sizes in segments:
                sums={0}
                for k in labels:
                    sums |= {v+t for v in sums for t in sizes[k]}
                if length not in sums:
                    expected=False
                    break
            assert expected == (line_obstruction([columns],labels) is None), (columns,labels)


if __name__ == '__main__':
    self_test()
    print("All 5,000 skyline/inventory pairs agree with direct placement enumeration.")
