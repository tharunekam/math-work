from collections import defaultdict
from math import isqrt
import json, sys, time

m, rounds, cap = map(int,sys.argv[1:4])
bound=isqrt(m*(m+1)*(2*m+1)//3)
nodes=[]; seen={}; edges=defaultdict(list); cursor=0
def add(w,h,mask,parts):
    t=w>h
    if t:w,h=h,w
    key=(w,h,mask)
    if w>bound or h>bound or key in seen:return
    if len(nodes)>=cap:raise OverflowError
    seen[key]=len(nodes);nodes.append((w,h,mask,t,parts))
def guillotine():
    global cursor
    while cursor<len(nodes):
        i=cursor; cursor+=1; w,h,mask,_,_=nodes[i]
        for shared,other in [(w,h)]+([(h,w)] if h!=w else []):
            for j,y,mj in edges[shared]:
                if not mask & mj and other+y<=bound:
                    add(shared,other+y,mask|mj,[(i,shared,0,0),(j,shared,0,other)])
            edges[shared].append((i,other,mask))
def windmill():
    forms=[]; width=defaultdict(list); height=defaultdict(list); dims=defaultdict(list)
    for i,(w,h,mask,_,_) in enumerate(nodes):
        for a,b in [(w,h)]+([(h,w)] if w!=h else []):
            f=(a,b,mask,i);forms.append(f);width[a].append(f);height[b].append(f);dims[a,b].append(f)
    for a,t,mt,it in forms:
        for c,left,ml,il in forms:
            if c>=a or t+left>bound or mt&ml:continue
            gap=a-c; H=t+left; used=mt|ml
            for _,q,mc,ic in width.get(gap,()):
                if q>=left or used&mc:continue
                used2=used|mc; r=t+q
                for wr,_,mr,ir in height.get(r,()):
                    if a+wr>bound or mr&used2:continue
                    for _,_,mb,ib in dims.get((gap+wr,left-q),()):
                        if mb&(used2|mr):continue
                        add(a+wr,H,used2|mr|mb,[(it,a,0,left),(ir,wr,a,left-q),(ib,gap+wr,c,0),(il,c,0,0),(ic,gap,c,left-q)])
def placement(i):
    w,h,mask,transpose,parts=nodes[i]
    if not parts:return [(mask.bit_length(),0,0,w,h)]
    tiles=[]
    for j,target_width,x,y in parts:
        for k,u,v,du,dv in placement(j):
            if nodes[j][0]!=target_width:u,v,du,dv=v,u,dv,du
            if transpose:tiles.append((k,y+v,x+u,dv,du))
            else:tiles.append((k,x+u,y+v,du,dv))
    return tiles
def cover():
    squares=[(mask,i) for i,(w,h,mask,_,_) in enumerate(nodes) if w==h]
    print('square-count',len(squares),flush=True)
    for n in range(2,m+1):
        goal=(1<<n)-1
        avail=defaultdict(list)
        for mask,i in squares:
            if mask>goal or mask==goal:continue
            for k in range(n):
                if mask&(1<<k):avail[k].append((mask,i))
        def extend(rest,used):
            if not rest:return used
            k=min((k for k in range(n) if rest&(1<<k)),key=lambda k:len(avail[k]))
            for mask,i in avail[k]:
                if mask&rest==mask:
                    ret=extend(rest^mask,used+[i])
                    if ret:return ret
        hit=extend(goal,[])
        if hit:
            print('PREFIX_WITNESS',json.dumps({'m':n,'boards':[{'s':nodes[i][0],'tiles':placement(i)} for i in hit]}),flush=True)
            return True
    return False
for k in range(1,m+1):add(k,2*k,1<<(k-1),())
try:
    guillotine();print('guillotine',len(nodes),flush=True)
    if cover():sys.exit(0)
    for n in range(rounds):
        before=len(nodes);windmill();print('windmill',n+1,len(nodes),flush=True);guillotine();print('plus joins',len(nodes),flush=True)
        if cover() or len(nodes)==before:break
except OverflowError:
    print('bounded-size catalogue at',len(nodes),flush=True);cover()
for i,(w,h,mask,_,_) in enumerate(nodes):
    if w==h:print('square',w,hex(mask),json.dumps(placement(i)),flush=True)
