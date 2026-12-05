import json,collections,random
def symmetry_seeds(boards,S,maxdepth=1,budget=12000):
 result=[];seen=set()
 def key(t):return tuple(sorted(map(tuple,t)))
 def transform(t,ox,oy,W,H,op):
  k,x,y,w,h=t;a=x-ox;b=y-oy
  if op&4:a,b,w,h=b,a,h,w;W,H=H,W
  if op&1:a=W-a-w
  if op&2:b=H-b-h
  return [k,ox+a,oy+b,w,h]
 def canonical(t):
  return min(key(transform(p,0,0,S,S,op) for p in t) for op in range(8))
 def variants(pts):
  xs=sorted(set(x for _,x,y,w,h in pts)|set(x+w for _,x,y,w,h in pts))
  ys=sorted(set(y for _,x,y,w,h in pts)|set(y+h for _,x,y,w,h in pts))
  xm={x:(1<<S)-1 for x in xs};ym={y:(1<<S)-1 for y in ys}
  for k,x,y,w,h in pts:
   a=((1<<h)-1)<<y;b=((1<<w)-1)<<x
   for i in xs:
    if x<i<x+w:xm[i]&=~a
   for i in ys:
    if y<i<y+h:ym[i]&=~b
  for i,x in enumerate(xs):
   for xx in xs[i+1:]:
    W=xx-x;cut=((1<<W)-1)<<x;eligible=[y for y in ys if (ym[y]&cut)==cut]
    for j,y in enumerate(eligible):
     for yy in eligible[j+1:]:
      H=yy-y;vert=((1<<H)-1)<<y
      if (xm[x]&xm[xx]&vert)!=vert:continue
      contained=[x<=t[1]<xx and y<=t[2]<yy for t in pts]
      if not(2<=sum(contained)<len(pts)):continue
      for op in range(1,8 if H==W else 4):
       v=[transform(t,x,y,W,H,op) if f else t for t,f in zip(pts,contained)]
       yield v
 front=[]
 for b in boards:
  k=canonical(b)
  if k not in seen:seen.add(k);front.append(b)
 for gen in range(1,maxdepth+1):
  new=[]
  for src in front:
   for v in variants(src):
    c=canonical(v)
    if c in seen:continue
    seen.add(c);new.append(v)
    if len(new)>=budget:break
   if len(new)>=budget:break
  result.extend(new);front=new
 return result
