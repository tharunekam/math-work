import base64,collections,gzip,hashlib,json,math,sys
from pathlib import Path
radius=int(sys.argv[1])
meta=json.loads(Path(f'upper-original-rotations-{radius}-index.json').read_bytes())
parts=meta['parts'];assert parts==[f'upper-original-rotations-{radius}-part-{i}.json' for i in range(len(parts))]
raw=gzip.decompress(base64.b64decode(''.join(json.loads(Path(p).read_text()) for p in parts)))
assert len(raw)==meta['bytes'] and hashlib.sha256(raw).hexdigest()==meta['sha256']
q=json.loads(raw);del raw
a,b=0,1
for i in range(radius+4):a,b=b,a+b
assert q['radius']==radius and q['minimumLevel']==7003 and q['minimumSplit']==46 and 4*20365011074<7003**3//2
assert sum(q['layers'])==q['projectiveBall']==2*a-6
reg={}
def add(w):
 n,b,z,x,e,h,s,t=w;a=1+n*x;c=n*z;u,v,p,r=a,c,1,0;cost=0;qs=[]
 while v:
  zq=(2*u+v)//(2*v) if v>0 else (2*(-u)+(-v))//(2*(-v))
  qs.append(zq);cost+=abs(zq)+1;u,v,p,r=-v,u-zq*v,-r,p-zq*r
 assert abs(u)==1
 d=u*p;raw=((a*d-1)//c)%n
 assert min(raw,n-raw)==e and s==(1 if raw==e else -1) and cost==h<=e and b==(e+h+1)//2 and h+abs(t)<=b
 a0,b0,c0,d0=1,0,0,1
 for zq in qs:a0,b0,c0,d0=(-(b0+a0*zq))%n,a0,(-(d0+c0*zq))%n,c0
 b0=(b0+a0*t)%n;d0=(d0+c0*t)%n
 assert a0 in (1,n-1) and c0==0 and d0==a0 and b0==(a0*s*b)%n
 reg[n]=min(reg.get(n,n),b)
for w in q['frames']:add(w)
for w in json.load(open('odd-gap59-upper-euclidean-frames.json')):add(w)
extra=json.loads(Path(f'upper-rotation-{radius}-extended-frames.json').read_bytes())
for w in extra:add(w)
dist=collections.Counter();prev=0;cases=0
for n,rows in q['byLevel']:
 assert n>prev and n>=7003 and n%2==1 and n<=q['height']+1;prev=n
 keys=set()
 for i,j,s,h in rows:
  key=(i,j,s)
  assert key not in keys and i>=46 and 0<=j-i<=1 and 200*j<=93*n and s in (0,1) and 0<=h<=radius
  assert j>=reg.get(n,n)
  keys.add(key);cases+=1;dist[h]+=1
result=dict(radius=radius,ball=q['projectiveBall'],height=q['height'],modulusTests=q['modulusTests'],physicalHits=q['physicalHits'],firstFramePruned=q['framePruned'],cases=cases,candidateModuli=len(q['byLevel']),initialFrames=len(q['frames']),extraFrames=len(extra),distances=dict(sorted(dist.items())),rotatedSeparation=radius+1)
print(json.dumps(result,separators=(',',':')))
