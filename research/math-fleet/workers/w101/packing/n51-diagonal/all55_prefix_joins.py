import hashlib, json, math, pathlib, urllib.request
from collections import Counter
from itertools import combinations

root=pathlib.Path.cwd()
archive=root/"catalog661.delta"
if not archive.exists():
 url="https://raw.githubusercontent.com/tharunekam/math-work/6eb58e4efab80442f3a75d7c9b33afdcc79615f4/research/math-fleet/workers/w101/packing/n51-diagonal/square-inventories-661564.delta"
 request=urllib.request.Request(url,headers={"User-Agent":"MathFleetW101/1.0"})
 with urllib.request.urlopen(request,timeout=60) as r: archive.write_bytes(r.read())
data=archive.read_bytes(); assert len(data)==3873269
assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()=="ed38646a0b5269259e6c7f424a127cd138d5b2af"
pool=set();last=delta=shift=0
for b in data:
 delta+=(b&127)<<shift
 if b&128:shift+=7
 else:last+=delta;pool.add(last);delta=shift=0
assert len(pool)==661564 and not shift
firsts={int(k,16):v for k,v in json.loads(pathlib.Path("boards55.json").read_text()).items()}
added=set(firsts)-pool;pool.update(firsts)
upper=126
prefix=[n*(n+1)*(n+2)//3 for n in range(upper+1)]
sides={n*n:n for n in range(2,math.isqrt(prefix[-1])+1,2)}
def size(mask):
 v=0
 while mask:
  bit=mask&-mask;k=bit.bit_length();v+=k*(k+1);mask-=bit
 return v
cached={}
def area(m):
 if m not in cached:cached[m]=size(m)
 return cached[m]
totals=[];near={};wins=[]
for A in firsts:
 compatible=sorted([b for b in pool if b&A==0],key=lambda b:(b.bit_length(),b));visited=set()
 def walk(mask,total,path,possible):
  if mask in visited:return
  visited.add(mask)
  if len(path)>1 and mask+1==(1<<mask.bit_length()):wins.append([mask.bit_length(),[f"{k:x}" for k in path]])
  for n in range(mask.bit_length(),upper+1):
   d=prefix[n]-total
   if d in sides:
    residue=((1<<n)-1)^mask;c=residue.bit_count()
    key=(n,residue)
    if key not in near or len(path)<len(near[key]["donors"]):
     near[key]={"n":n,"card":c,"side":sides[d],"residual":f"{residue:x}","donors":[f"{r:x}" for r in path],"alreadyCatalogue":residue in pool}
    if residue in pool:wins.append([n,[f"{r:x}" for r in path+[residue]]])
  for b in possible:
   rest=[z for z in possible if z&b==0]
   walk(mask|b,total+area(b),path+[b],rest)
 walk(A,19600,[A],compatible)
 totals.append({"anchor":f"{A:x}","newIn661564":A in added,"compatible":len(compatible),"unions":len(visited)})
 print("anchor",f"{A:x}",len(compatible),len(visited),len(near),len(wins),flush=True)
out={"catalogue":len(pool),"newIn661564":len(added),"anchors":totals,"multiSquareSolutions":wins,"residuals":sorted(near.values(),key=lambda r:(r["card"],r["n"],r["residual"]))}
pathlib.Path("all55-prefix-joins.json").write_text(json.dumps(out)+"\n")
print("total",len(pool),len(added),len(near),len(wins),flush=True)
