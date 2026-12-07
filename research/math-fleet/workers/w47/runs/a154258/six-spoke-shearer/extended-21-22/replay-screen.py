"""Independent full unsieved screen of the 20 exact split quotient budgets."""
from pathlib import Path
import json, subprocess, tempfile, hashlib
P=Path(__file__).resolve().parent
data=(P/'extend-bounds.json').read_bytes()
assert hashlib.sha256(data).hexdigest()=='ea0c72099dd25e38a728d974fe1db08acb34873d10b2941dca33b057af753676'
rows=json.loads(data)
L=[2,1]
for _ in range(3*31*29):L.append(L[-2]+L[-1])
inputs=[]
for row in rows:
 a,b=row['S'];m=row['m']
 def q(k):
  v,r=divmod(L[k*a*b]*L[k],L[k*a]*L[k*b]);assert r==0;return v
 v=q(m)
 if m==3:v,r=divmod(v,q(1));assert r==0
 assert v==row['N']
 inputs.append(f'{a} {b} {m} {v}')
with tempfile.TemporaryDirectory() as tmp:
 exe=Path(tmp)/'screen'
 subprocess.run(['g++','-O3',str(P/'independent_full_screen.cpp'),'-lgmp','-o',str(exe)],check=True)
 lines=subprocess.run([str(exe),'100000000'],input='\n'.join(inputs)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
 assert len(lines)==len(rows)==20
 improved=count=0
 for row,line in zip(rows,lines):
  a,b=row['S'];m=row['m'];h=2*m*a*b;T=h*100000001+1
  d=list(map(int,line.split()));N=row['N']
  assert d[:4]==[a,b,m,100000000] and d[4]==40000000 and len(d[6:])==d[5]
  assert sorted(d[6:])==row['candidates'] and T==row['tail'] and not row['known']
  assert all(N%p==0 and p%h==1 and p%5 in (1,4) and p<T for p in d[6:])
  best=0;prefix=1
  for k in range(len(d[6:])+1):
   if k:prefix*=d[5+k]
   if prefix>N:break
   j=0
   while prefix*T**(j+1)<=N:j+=1
   best=max(best,k+j)
  assert best==row['bound']
  improved+=best<row['old'];count+=d[4]
 assert improved==14 and count==800000000
 print('PASS',count,'full unsieved candidates;',improved,'strict improvements')
