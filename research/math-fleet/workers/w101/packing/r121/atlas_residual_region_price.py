"""Price exchanges of complete rectangular subassemblies between checked square tilings."""
from collections import defaultdict,Counter
from functools import lru_cache


def subintervals(tiles,axis):
    coords=sorted({b[axis] for b in tiles}|{b[axis]+b[axis+2] for b in tiles})
    out=[]
    for i,x in enumerate(coords):
        for y in coords[i+1:]:
            inside=intersects=0
            for k,u,v,w,h in tiles:
                p,end=(u,u+w) if axis==1 else (v,v+h)
                bit=1<<(k-1)
                if p>=x and end<=y:inside|=bit
                if p<y and end>x:intersects|=bit
            if inside:out.append((x,y,inside,intersects))
    return out


def region_tables(boards):
    shapes=defaultdict(dict);contexts={}
    for mask,(side,g) in boards.items():
        xs=subintervals(g,1);ys=subintervals(g,2);found=[]
        for x,r,xi,xh in xs:
            for y,t,yi,yh in ys:
                inside=xi&yi
                if not inside or inside==mask or inside!=xh&yh:continue
                w,h=r-x,t-y;key=min(w,h),max(w,h)
                if inside not in shapes[key]:
                    sub=[(k,u-x,v-y,ww,hh) for k,u,v,ww,hh in g if inside&(1<<(k-1))]
                    if w>h:sub=[(k,v,u,hh,ww) for k,u,v,ww,hh in sub]
                    shapes[key][inside]=sub
                found.append((inside,key,x,y,w>h))
        contexts[mask]=found
    return shapes,contexts


def exchange(boards,shapes,contexts,weights,keep=60):
    from balance import check_box
    n=len(weights)
    @lru_cache(None)
    def price(m):
        if not m:return 0
        b=m&-m
        return weights[b.bit_length()-1]+price(m^b)
    sorted_shape={key:sorted((price(sub),sub) for sub in lib if sub.bit_length()<=n)
                  for key,lib in shapes.items()}
    out={};best=None;tried=0
    for board,(side,g) in boards.items():
        if board.bit_length()>n:continue
        for original,key,x,y,transpose in contexts.get(board,()):
            rest=board^original;outside=price(rest)
            for cost,sub in sorted_shape[key]:
                if outside+cost>=0:break
                if rest&sub:continue
                m=rest|sub
                if m==board or m in out:continue
                tried+=1
                if best is None or outside+cost<best:best=outside+cost
                if len(out)>=keep:continue
                data=shapes[key][sub]
                rem=[z for z in g if rest&(1<<(z[0]-1))]
                if transpose:patch=[(k,x+v,y+u,hh,ww) for k,u,v,ww,hh in data]
                else:patch=[(k,x+u,y+v,ww,hh) for k,u,v,ww,hh in data]
                final=rem+patch;check_box(side,side,final)
                assert sum(1<<(z[0]-1) for z in final)==m and m.bit_count()==len(final)
                out[m]=dict(n=n,mask=str(m),side=side,price=price(m),source=str(board),
                            replaced=str(original),inserted=str(sub),tiles=final)
    return list(out.values()),dict(negative_exchanges=tried,best_price=best)
