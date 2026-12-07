"""Necessary simultaneous positions for oblongs forced on residual row or column intervals."""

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



def forced_lines(boards,labels,cutoff=63):
    bits=(1<<(cutoff+1))-1
    def spans(available):
        out=1
        for k in available:
            out=(out|(out<<k)|(out<<(k+1)))&bits
        return out
    labels=set(labels)
    full=spans(labels)
    forced=[[] for _ in range(cutoff+1)]
    for k in labels:
        lost=full & ~spans(labels-{k})
        while lost:
            bit=lost&-lost
            forced[bit.bit_length()-1].append(k)
            lost^=bit
    requirements={}
    def record(length,b,horizontal,l,r,bottom,top):
        if length>cutoff:return
        for k in forced[length]:
            requirements.setdefault(k,[]).append((b,horizontal,l,r,bottom,top))
    for b,cols in enumerate(boards):
        side=len(cols)
        for l,r,h in maximal_boxes(cols,0,side):
            top=min(cols[l-1] if l else side,cols[r] if r<side else side)
            record(r-l,b,True,l,r,side-h,top)
        x=0
        while x<side:
            r=x+1
            while r<side and cols[r]==cols[x]:r+=1
            if cols[x]<side:record(side-cols[x],b,False,x,r,cols[x],side)
            x=r
    for k,req in requirements.items():
        owners={c[0] for c in req}
        if len(owners)>1:
            return dict(label=k,reason="required on different boards",requirements=req)
        cols=boards[req[0][0]]
        side=len(cols)
        for w,h in ((k,k+1),(k+1,k)):
            loX,hiX,loY,hiY=0,side-w,0,side-h
            for b,horizontal,l,r,y,t in req:
                if horizontal:
                    loX=max(loX,l);hiX=min(hiX,r-w)
                    loY=max(loY,t-h);hiY=min(hiY,y)
                else:
                    loX=max(loX,r-w);hiX=min(hiX,l)
                    loY=max(loY,y);hiY=min(hiY,t-h)
            if loY<=hiY and any(max(cols[x:x+w])<=hiY for x in range(loX,hiX+1)):
                break
        else:
            return dict(label=k,reason="no common orientation and position",requirements=req)
    return None


def explicit_obstruction(boards,labels,cutoff=63):
    def spans(labels):
        result={0}
        for k in labels:
            result |= {v+w for v in result for w in (k,k+1) if v+w<=cutoff}
        return result
    full=spans(labels)
    forced={k:full-spans(labels-{k}) for k in labels}
    requirements={k:[] for k in labels}
    for b,cols in enumerate(boards):
        s=len(cols)
        for y in range(s):
            x=0
            while x<s:
                if cols[x]>y:
                    x+=1
                    continue
                r=x+1
                while r<s and cols[r]<=y:r+=1
                for k in labels:
                    if r-x in forced[k]: requirements[k].append((b,True,x,r,y))
                x=r
        for x,y in enumerate(cols):
            for k in labels:
                if s-y in forced[k]: requirements[k].append((b,False,y,s,x))
    for k,lines in requirements.items():
        if not lines: continue
        b=lines[0][0]
        if any(other!=b for other,horiz,l,r,p in lines):return True
        s=len(boards[b])
        hit=False
        for w,h in ((k,k+1),(k+1,k)):
            for x in range(s-w+1):
                for y in range(max(boards[b][x:x+w]),s-h+1):
                    if all((l<=x and x+w<=r and y<=p<y+h) if horiz else
                           (l<=y and y+h<=r and x<=p<x+w) for other,horiz,l,r,p in lines):
                        hit=True;break
                if hit:break
            if hit:break
        if not hit:return True
    return False
