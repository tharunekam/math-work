"""Close a square-inventory atlas under coordinate-checked oblong substitutions."""
import base64, gzip, json, time
from pathlib import Path

def read(name, revision):
    return (Path(__file__).resolve().parent.parent / name).read_bytes()
from collections import defaultdict
from functools import lru_cache
from math import isqrt
from hashlib import sha256
R="0949ca3d2f79a8281ca97b3f87011a9a6abe8c29"
def get_masks():
 cat=json.loads(read("r121/finite-square-inventory-masks.json",R));b=base64.b64decode(cat["gzip_base64"]);assert sha256(b).hexdigest()==cat["compressed_sha256"];mask=delta=shift=0;result=set()
 for v in gzip.decompress(b):
  delta|=(v&127)<<shift
  if v&128:shift+=7;continue
  mask+=delta;delta=shift=0;result.add(mask)
 assert len(result)==40299
 return result
def unit(k,mask,rows):
 box=bytearray(k*(k+1));seen=0
 for v,x,y,w,h in rows:
  assert min(w,h)==v and max(w,h)==v+1 and 0<=x<=k-w and 0<=y<=k+1-h and not (seen>>(v-1)&1)
  seen|=1<<(v-1)
  for j in range(y,y+h):
   for i in range(x,x+w):box[j*k+i]+=1
 assert min(box)==max(box)==1 and seen==mask
def macros():
 out=defaultdict(list);num=cells=0
 for file in ("n51-cpsat/oblong-refinements-through29.json","n51-cpsat/oblong-refinements-30-35.json"):
  cat=json.loads(read(file,R))
  for rec in cat["catalogue"]:
   k=rec["k"]
   for ms,rows in rec["recipes"]:
    m=int(ms);unit(k,m,rows);num+=1;cells+=k*(k+1);out[k].append(m)
 out[55].append((1<<20)-1)
 return out,num,cells
def build(inventories,spec,maxN):
 have={m for m in inventories if m.bit_length()<=maxN}
 ancestry={};queue=list(have);at=0
 while at<len(queue):
  m=queue[at];at+=1
  for k,recipes in spec.items():
   bk=1<<(k-1)
   if not (m&bk):continue
   rem=m^bk
   for child in recipes:
    if rem&child:continue
    new=rem|child
    if new not in have:
     have.add(new);queue.append(new);ancestry[new]=(m,k,child)
 return have,ancestry
def exact(n,all_masks,cap=180000):
 valid=sorted([m for m in all_masks if m.bit_length()<=n],key=lambda m:(-m.bit_count(),m))
 # In each column k, bit i records whether inventory i consumes label k.
 cols=[bytearray((len(valid)+7)//8) for _ in range(n)]
 for i,m in enumerate(valid):
  for _ in range(m.bit_count()):
   bit=m&-m;m^=bit;j=bit.bit_length()-1;cols[j][i>>3]|=1<<(i&7)
 cols=[int.from_bytes(v,"little") for v in cols]
 @lru_cache(maxsize=256)
 def conflict(i):
  v=valid[i];merged=0
  while v:
   bit=v&-v;v^=bit;merged|=cols[bit.bit_length()-1]
  return merged
 deadline=False;visits=0;depth=0
 def rec(rem,pool,path):
  nonlocal deadline,visits,depth
  visits+=1;depth=max(depth,len(path))
  if not rem:return path
  if visits>cap:deadline=True;return None
  if not pool or rem.bit_count()<7:return None
  best=None;size=10**9;left=rem
  while left:
   bit=1<<(left.bit_length()-1);left^=bit
   opts=cols[bit.bit_length()-1]&pool;l=opts.bit_count()
   if l==0:return None
   if l<size:size=l;best=opts
  while best:
   bit=best&-best;best^=bit;i=bit.bit_length()-1
   sol=rec(rem^valid[i],pool&~conflict(i),path+[valid[i]])
   if sol:return sol
   if deadline:return None
  return None
 answer=rec((1<<n)-1,(1<<len(valid))-1,[])
 return dict(n=n,boards=len(valid),visits=visits,max_depth=depth,status="witness" if answer else "partial" if deadline else "excluded",solution=[hex(x) for x in answer] if answer else [])

raw=get_masks();raw.update(int(x,16) for x in ["4b000db08d78f","201330f5bdff7","5007803b3fe5e","64e24025fdfb","49418072c1deb","4d930027f2a2","4d930027d5f6","16d803ae852d","500b60197abf6","26d8035e852d","4941807491ef2","20db10007b8fd","106c904f58459","16d8038cfdc3","4a1180b469965","1064906f5fd7f","4d930017b7be","106c9056d8455","4a1180b459aa5","106c900f9cffb","4a2180b169967","4a1180b1ac379","106c903ad8457","106c9056d882d","106c905698dfd","4a2180b239aa5","4d93001baf7f","106c9016ddbef","106c90567833e","106c903ad882f","4a2180b265963","106c903a98dff","4a2180b255aa3","4a2180b2658de","106c905658fb7","4f36b5ffddeba","4f36b5ffddde7","7e23e7f681ff6","c000ff0ff","c30ff0cf3f","330cc30c33fc","ccf0f03c3c","c03c3ccf03c","3fffc0c0cc","4b0005b1afaf7","39a110935ff3","48583030db0bf","485830315a87f","485830303ebfb","4858303152edf","485820327feff","74db37e75dfbf","7b4b99e3dffed","15004a84e","414098840","401c0d30","26080f44","2a00d44e","2a01344d","2c00b42b","4301b017","4301c0f1","43081c6c","4500f027","45016169","45019817","45026243","45026420","4600e0e9","8181c271","81826472","818264a8","818434ca","8184386c","8184588b","8281a842","82823474","828234aa","82826841","8282a417","8300e1b0","83013278","83016821","100c2c1c6","100c462c9","1018161c6","1018162a4","10181a24e","200a461c8","200a84ca2","200b02c92","200c252c8","200c261c4","200c26269","200c82c62","200c82c91","4007019b4","64f29188","10500ca081","20a0152081","10500b2082","20a014c082","11400b4030","2018416220","15bb","4dd3","119d3","71e3","161e3","1fd","5bd","a9d5","265c5","8c5c5","23b9","1007a19","200ec19","a8749","261709","8c1709","107b1","20ed1","114791","8a1c91","8a2711","1143311","2285511","10c3611","4183611","2185a11","8305a11","1141e21","8a07221","8a09c21","1140cc21","22815421","10c0d821","4180d821","21816821","41415841","105032841","20a054841","414056081","82809a081","9fe","17e","237e","22b66","455a6","107c6","452646","22af2","1cf2","58f2","8a1b12","1142d12","8a06c22","1140b422","10502c842","20a053042","414095042","82806a082","20e7c","1070ec","1051310c","1502e0c","4c0740c","1180740c","11f4","21cf4","834f4","5574","133a4","463a4","82a3c4","1321e8","4621e8","1007368","200e568","8038a68","2193a8","8313a8","545c8","8191648","20311648","4510788","8288e88","130e88","460e88","202885908","200e0b30","8a006c030","4320790","10620790","228d90","40070d90","800e1590","200382990","8190e90","20310e90","451690","201905910","803105910","4509910","105101e10","202883a10","2283620","4505a20","4140262080","10050200198100"])
choices,count,cells=macros();print(json.dumps(["recipes",count,cells]),flush=True)
overall,parents=build(raw,choices,96);print(json.dumps(["closure",len(raw),len(overall),len(parents)]),flush=True)
for n in [39,42,46,48,50,51,52,54,55,56,58,60,63,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96]+[n for n in range(39,97) if n%4!=1 and n not in (39,42,46,48,50,51,52,54,55,56,58,60,63,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96)]:
 t=time.monotonic();res=exact(n,overall);res["seconds"]=round(time.monotonic()-t,3)
 if res["solution"]:
  def witness(x):
   m=int(x,16)
   if m not in parents:return [x]
   out,k,r=parents[m];return [x,k,hex(r),witness(hex(out))]
  res["recipes"]=[witness(m) for m in res["solution"]]
 print(json.dumps(res),flush=True)
