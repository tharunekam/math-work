"""Enumerate positive, distinct-label guillotine rectangle dissections."""
from collections import defaultdict
from itertools import product
from math import isqrt
import argparse,json

def guillotine(n,leaves,side_limit,top_limit=None):
    # A stored tree's outside dimensions are in ascending order. A cut records
    # its common height and both child widths and inventories.
    index=[{},defaultdict(list)]
    by_shape=[{},{}]
    for k in range(1,n+1):
        mask=1<<(k-1)
        by_shape[1][k,k+1,mask]=k
        index[1][k].append((k+1,mask,True))
        index[1][k+1].append((k,mask,False))
    squares={}
    clipped=[]
    for t in range(2,leaves+1):
        current={}
        censored=False
        for a in range(1,t//2+1):
            b=t-a
            for h,left in index[a].items():
                right=index[b].get(h,[])
                for i,(w1,m1,rotate1) in enumerate(left):
                    for j in range(i+1 if a==b else 0,len(right)):
                        w2,m2,rotate2=right[j]
                        w=w1+w2
                        if m1&m2 or w>side_limit or h>side_limit:continue
                        short,long=sorted((w,h));m=m1|m2
                        key=(short,long,m)
                        if key in current:continue
                        current[key]=(h,w1,m1,w2,m2)
                        if short==long:squares[m]=(short,t)
                        if top_limit and len(current)>=top_limit:
                            censored=True
                            break
                    if censored:break
                if censored:break
            if censored:break
        clipped.append(censored)
        by_shape.append(current)
        idx=defaultdict(list)
        for w,h,m in current:
            idx[h].append((w,m,False))
            if w!=h:idx[w].append((h,m,True))
        index.append(idx)

    def recover(w,h,m):
        t=m.bit_count()
        node=by_shape[t][min(w,h),max(w,h),m]
        if t==1:return [(node,0,0,w,h)]
        hh,w1,m1,w2,m2=node
        p=recover(w1,hh,m1)+[(k,x+w1,y,ww,hh2) for k,x,y,ww,hh2 in recover(w2,hh,m2)]
        if w==w1+w2 and h==hh:return p
        assert w==hh and h==w1+w2
        return [(k,y,x,hh2,ww) for k,x,y,ww,hh2 in p]
    return by_shape,recover,clipped

def pinwheels(layers, recover, side_limit, corner_cap, total_cap):
    """Four clockwise arms enclosing a filled fifth rectangle. All dimensions
    and positions below are exact integers. Transpose/reflection covers both
    handednesses. Store a single witness for each square inventory."""
    tiles=defaultdict(list)
    arms=defaultdict(lambda:defaultdict(list))
    for t,layer in enumerate(layers):
        for w,h,m in layer:
            tiles[w,h].append((t,m))
            if w!=h:tiles[h,w].append((t,m))
            if t<=corner_cap:
                arms[w][h].append((t,m))
                if w!=h:arms[h][w].append((t,m))
    out={}
    for s in range(2,side_limit+1,2):
        for a,by_b in arms.items():
            if a>=s or s-a not in arms:continue
            for b,choices_nw in by_b.items():
                if b>=s or s-b not in arms:continue
                for c,choices_ne in arms[s-a].items():
                    if c<=b or c>=s:continue
                    for d,choices_sw in arms[s-b].items():
                        if d>=a:continue
                        choices_se=arms.get(s-d,{}).get(s-c)
                        if not choices_se:continue
                        choices_center=tiles.get((a-d,c-b))
                        if not choices_center:continue
                        coord=[(0,0,a,b),(a,0,s-a,c),(d,c,s-d,s-c),(0,b,d,s-b),(d,b,a-d,c-b)]
                        lists=(choices_nw,choices_ne,choices_se,choices_sw,choices_center)
                        for results in product(*lists):
                            if sum(x[0] for x in results)>total_cap:continue
                            mask=0
                            for _,m in results:
                                if mask&m:break
                                mask|=m
                            else:
                                if mask in out:continue
                                out[mask]=(s,[(x,y,w,h,m) for (x,y,w,h),(_,m) in zip(coord,results)])
    def place(witness):
        s,parts=witness
        placement=[]
        for x,y,w,h,m in parts:
            placement.extend((k,x+xx,y+yy,ww,hh) for k,xx,yy,ww,hh in recover(w,h,m))
        return s,placement
    return out,place

def compositions(n,leaves,side,corner_cap,total_cap,layer_limit):
    from complements import verify
    layers,recover,clipped=guillotine(n,leaves,side,layer_limit)
    print('layer sizes',list(map(len,layers)),'truncated',clipped,flush=True)
    out={}
    for layer in layers:
        for w,h,m in layer:
            if w==h:out[m]=(w,recover(w,h,m))
    print('guillotine squares',len(out),flush=True)
    if corner_cap:
        pw,place=pinwheels(layers,recover,side,corner_cap,total_cap)
        print('pinwheels',len(pw),flush=True)
        for m,v in pw.items():
            if m not in out:out[m]=place(v)
    for m,(w,p) in out.items():
        verify(w,[k+1 for k in range(m.bit_length()) if m&(1<<k)],p)
    return out

if __name__=='__main__':
    from lift import exact_cover
    ap=argparse.ArgumentParser()
    ap.add_argument('--n',type=int,default=75)
    ap.add_argument('--leaves',type=int,default=16)
    ap.add_argument('--side',type=int,default=240)
    ap.add_argument('--corner-cap',type=int,default=4)
    ap.add_argument('--total-cap',type=int,default=25)
    ap.add_argument('--layer-limit',type=int,default=100000)
    a=ap.parse_args()
    out=compositions(a.n,a.leaves,a.side,a.corner_cap,a.total_cap,a.layer_limit)
    for n in range(39,a.n+1):
        if n%4==1:continue
        result,nodes,limited=exact_cover(out,n,100000)
        print(json.dumps({'n':n,'nodes':nodes,'truncated':limited,'witness':[out[m] for m in result] if result else None}),flush=True)
