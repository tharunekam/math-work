import itertools,functools
@functools.lru_cache(None)
def models(q,r):
 qs=[q>>i&3 for i in (0,2,4)];rs=[r>>i&3 for i in (0,2,4)]
 for parts in itertools.product(range(8),repeat=3):
  if [v.bit_count() for v in parts]!=rs or [3-sum(v>>j&1 for v in parts) for j in range(3)]!=qs:continue
  src=[v<<3 for v in parts]+[sum((not(v>>j&1))<<i for i,v in enumerate(parts)) for j in range(3)]
  ne=[i for i in range(3) if src[i].bit_count()<2];assert len(ne)==2
  for ex in itertools.product(range(3),repeat=2):
   holes=[(1<<i)|(56^(1<<(3+j))) for i,j in zip(ne,ex)]
   if any(any((t>>i&1) and (src[i]&t).bit_count()>=2 for i in range(6)) for t in holes):continue
   if any(not any(t&s==t for t in holes) and not any((s>>i&1) and (src[i]&s).bit_count()>=2 for i in range(6)) for s in range(64) if s.bit_count()==4):continue
   yield tuple(src),tuple(holes)
@functools.lru_cache(None)
def marks(src,h,us):
 full={}
 candidate=[64|(7^(1<<i)) for i in range(3)]+[64|(56^(8<<i)) for i in range(3)]
 for pat in itertools.product(range(3),repeat=6):
  I=sum((e==1)<<i for i,e in enumerate(pat));O=sum((e==2)<<i for i,e in enumerate(pat))
  local=[v+(int(e==2)<<6) for v,e in zip(src,pat)]+[I]
  a=(I&7).bit_count();c=(I>>3).bit_count();i=(O&7).bit_count();j=(O>>3).bit_count()
  weight=sum(us[k] for k in range(6) if O>>k&1)
  pot=[k for k,t in enumerate(candidate) if not any((t>>k&1) and (s&t).bit_count()>=2 for k,s in enumerate(local))]
  clauses=[]
  for mt in range(64):
   if mt.bit_count()!=3:continue
   ss=mt|64
   if any(t&ss==t for t in h) or any((ss>>k&1) and (v&ss).bit_count()>=2 for k,v in enumerate(local)):continue
   mask=sum(1<<k for k in pot if candidate[k]&ss==candidate[k])
   if not mask:break
   clauses.append(mask)
  else:
   permitted=sum(1<<k for k in pot);sub=permitted
   while True:
    if all(sub&m for m in clauses):full.setdefault((a,c,i,j,(sub&7).bit_count(),(sub>>3).bit_count()),set()).add(weight)
    if not sub:break
    sub=(sub-1)&permitted
 return full
