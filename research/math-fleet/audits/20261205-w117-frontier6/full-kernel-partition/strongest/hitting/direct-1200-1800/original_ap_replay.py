"""Independently replay the original 2,279 positive AP choices and original signed negative clauses."""
import sys

def verifier(data):
 assert sys.byteorder=="little"
 rows=[tuple(map(int,l.split()[:-1])) for l in data.decode().splitlines()[1:]]
 edges=[tuple(v-1 for v in r) for r in rows if all(l>0 for l in r)];assert len(edges)==2279
 forb=[tuple(-v-1 for v in r) for r in rows if all(l<0 for l in r)]
 unit=0;pair=[0]*278;tri=[[0]*278 for _ in range(278)]
 for a in forb:
  if len(a)==1:unit|=1<<a[0]
  elif len(a)==2:pair[a[0]]|=1<<a[1];pair[a[1]]|=1<<a[0]
  else:
   assert len(a)==3
   for i in range(3):
    for j in range(3):
     if i!=j:tri[a[i]][a[j]]|=1<<a[3-i-j]
 masks=[sum(1<<v for v in e) for e in edges]
 def replay(raw,guard):
  w=memoryview(raw).cast('H');cur=forced=branch=leaves=0
  def put(rs,bs,x):
   assert not (bs>>x&1);bs|=pair[x]
   for y in rs:bs|=tri[x][y]
   return (x,)+rs,bs
  def walk(rs,rm,bs):
   nonlocal cur,forced,branch,leaves
   i=w[cur]-1;cur+=1;assert 0<=i<len(edges) and masks[i]&rm==0;n=0
   for x in edges[i]:
    if bs>>x&1:continue
    new,b=put(rs,bs,x);walk(new,rm|(1<<x),b);bs|=1<<x;n+=1
   if n==0:leaves+=1
   elif n==1:forced+=1
   else:branch+=1
  rs=();bs=unit
  for v in guard:
   if v<0:bs|=1<<(-v-1)
  for v in guard:
   if v>0:rs,bs=put(rs,bs,v-1)
  walk(rs,sum(1<<v for v in rs),bs);assert cur==len(w)
  return dict(nodes=cur,true_conflicts=leaves,multiway_resolutions=branch,single_red_inferences=forced)
 return replay
