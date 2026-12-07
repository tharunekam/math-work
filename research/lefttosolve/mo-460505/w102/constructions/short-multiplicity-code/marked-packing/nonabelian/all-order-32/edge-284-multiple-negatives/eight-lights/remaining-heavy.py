import runpy
lib=runpy.run_path("fill-spares.py")
globals().update({k:v for k,v in lib.items() if not k.startswith("_")})
def prepare(s):
 x=s['marks'];B=s['blocks'];H=x[:5];known=set(x)|set().union(*map(set,B));blocked=set(known);owner={}
 for y,z in combinations(known,2):blocked.update(sec(y,z))
 pairs=set()
 for i,b in enumerate(B):
  for y,z in combinations(b,2):
   pairs.add(tuple(sorted((y,z))))
   for p in sec(y,z):owner[p]=i
 for i,h in enumerate(H):
  for u in known-{h}:
   if tuple(sorted((h,u))) in pairs:continue
   for p in sec(h,u):owner[p]=10+i
 blocked.update(owner)
 coord=[];future=[]
 for u in range(1,3**7):
  if canon(u)!=u or u in blocked:continue
  new={};ok=True
  for i,h in enumerate(H):
   for p in sec(h,u):
    if p in owner and owner[p]!=10+i:ok=False
    if p in new and new[p]!=10+i:ok=False
    new[p]=10+i
  if ok:coord.append(u);future.append(new)
 g=[]
 for j,u in enumerate(coord):
  forbid=set()
  for k in known:forbid.update(sec(k,u))
  mask=0
  for h,v in enumerate(coord):
   if h==j or v in forbid:continue
   if any(p in future[h] and future[h][p]!=v0 for p,v0 in future[j].items()):continue
   mask|=1<<h
  g.append(mask)
 return dict(required=37-len(known),domain=coord,adjacency=[hex(a) for a in g])
def main():
 pool=json.loads(Path('complete-double-hosts.json').read_bytes());rows=[]
 for i,s in enumerate(pool):rows.append(prepare(s))
 print('domains',Counter((r['required'],len(r['domain'])) for r in rows))
 Path('heavy-extension-graphs.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
if __name__=='__main__':main()
