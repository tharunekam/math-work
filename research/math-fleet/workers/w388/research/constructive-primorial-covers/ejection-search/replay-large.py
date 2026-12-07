import json,hashlib,sys
from pathlib import Path
from math import isqrt
from collections import Counter
p=Path(sys.argv[1]);z=json.loads(p.read_bytes());end=z['last_prime'];sieve=bytearray(b'\1')*(end+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(end)+1):
 if sieve[d]:sieve[d*d::d]=bytes(len(sieve[d*d::d]))
ps=[i for i,v in enumerate(sieve) if v];assert len(ps)==z['prime_count']==len(z['residues'])
g=z['gap'];hits=bytearray(g+1)
for p0,r in zip(ps,z['residues'],strict=True):
 assert type(r) is int and 0<=r<p0
 for a in range(r,g+1,p0):hits[a]+=1
f=Counter(hits);holes=[i for i,v in enumerate(hits) if not v];assert holes==[0,g];assert z['covered_interval']==[1,g-1]
print(json.dumps({'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'prime_count':len(ps),'max_prime':ps[-1],'gap':g,'covered':g-1,'extremal_equality_claimed':False,'single_hits':f[1],'max_multiplicity':max(f),'incidences':sum(hits),'endpoints':holes},indent=2))
