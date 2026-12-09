import re,sys
def load(p):
 d={}
 for l in open(p):
  l=re.sub(r" nodes=\d+","",l.strip())
  a=l.split(" ",4)
  k=tuple(map(int,a[:4]))
  assert k not in d
  d[k]=a[4]
 return d
a,b=map(load,sys.argv[1:])
assert a==b,[(k,a.get(k),b.get(k)) for k in a.keys()|b.keys() if a.get(k)!=b.get(k)][:10]
print("cases",len(a),"degenerate",sum(v=="degenerate" for v in a.values()),"covered",sum(v=="covered" for v in a.values()),"graph",sum("graph=excluded" in v for v in a.values()),"hyper",sum("hit=0" in v for v in a.values()),"survivors",sum("hit=1" in v for v in a.values()))
