"""Replay each positive congruence certificate directly over the binary polynomial modulus."""
import csv,gzip,hashlib,json,math,runpy
from pathlib import Path
ROOT=Path(__file__).resolve().parent
V=runpy.run_path(str(ROOT/'verify-rational-simple.py'));N=65535;f=65581
assert V['field'](16,f)
with (ROOT/'smooth-mod65535.csv').open() as src,(ROOT/'unit-smooth-mod65535.csv').open('w',newline='') as dest:
 reader=csv.reader(src);next(reader);writer=csv.writer(dest,lineterminator='\n');writer.writerow('residue output x1 x2 x3'.split());good=set()
 for row in reader:
  r,y,*xs=map(int,row)
  if math.gcd(r,N)!=1:continue
  assert r not in good and 0<=r<N
  d=r if r%2 else r+N
  if d==1:d+=2*N
  assert len({t for x in xs for t in [x,x^1]})==6
  for x in xs:
   assert V['pow2'](x,d,f)^V['pow2'](x^1,d,f)==y
   assert V['pow2'](x,d-1,f)!=V['pow2'](x^1,d-1,f)
  writer.writerow(row);good.add(r)
missing=sorted({r for r in range(N) if math.gcd(r,N)==1}-good);assert len(good)==32729 and len(missing)==39
tags=[]
for r in (3,5,7,11,13):
 for k in range(1,16,2):
  residue=sum(pow(2,j*k,N) for j in range(r))%N
  assert residue in good;tags.append((r,k,residue))
raw=(ROOT/'unit-smooth-mod65535.csv').read_bytes();gz=gzip.compress(raw,compresslevel=9,mtime=0);(ROOT/'unit-smooth-mod65535.csv.gz').write_bytes(gz)
j={'modulus':N,'field_polynomial':f,'tested_units':32768,'successful_residues':len(good),'uncertified_residues':missing,'repunit_pairs':tags,'raw_sha256':hashlib.sha256(raw).hexdigest(),'compressed_bytes':len(gz),'compressed_sha256':hashlib.sha256(gz).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(gz)).encode()+b'\0'+gz).hexdigest()}
(ROOT/'unit-smooth-mod65535.json').write_text(json.dumps(j,indent=2)+'\n')
print('Verified all',len(good),'of',32768,'unit residue classes with supplied six-input witnesses.');print('All',len(tags),'odd repunit step/length residue pairs also verified.');print('Uncertified residues:',missing)
