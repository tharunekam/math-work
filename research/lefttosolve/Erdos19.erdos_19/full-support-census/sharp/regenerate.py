"""Regenerate positive upper bounds in normal mask order, then verify them."""
from pathlib import Path
import collections,subprocess,tempfile,hashlib,gzip,sys
here=Path(__file__).resolve().parent
parent=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'all-colorings.tsv.gz'
rows=collections.defaultdict(list)
for row in gzip.open(parent,'rt'):
 masks=row.split()[0];rows[len(masks.split(','))].append(masks)
with tempfile.TemporaryDirectory() as tmp:
 out=Path(tmp);exe=out/'colors'
 subprocess.run(['c++','-O3','-std=gnu++20',str(here/'bounded-colors.cpp'),'-o',str(exe)],check=True)
 data=[]
 for rank in range(6,12):
  inputs='\n'.join(rows[rank])+'\n'
  sols={}
  for bound,nodes in [(11,700),(12,500)]:
   r=subprocess.run([str(exe),'30',str(nodes),str(bound)],input=inputs,capture_output=True,text=True,check=True)
   sols[bound]=[[int(k) for k in a.split()] for a in r.stdout.splitlines()]
  for i,mask in enumerate(rows[rank]):
   bound=11 if sols[11][i][1] else 12;v=sols[bound][i]
   assert v[0]==i and v[1]>=1
   data.append(mask+'\t'+str(bound)+'\t'+''.join(format(c,'x') for c in v[2:])+'\n')
 dest=out/'recomputed.tsv.gz'
 with dest.open('wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='',compresslevel=9) as z:z.write(''.join(data).encode())
 digest=hashlib.sha256(dest.read_bytes()).hexdigest()
 assert digest=='c693303ee64e2a74dcce5390bc8d426e499ce4df3a8335801529a3591f5bb9ff'
 subprocess.run([sys.executable,str(here/'check.py'),str(parent),str(dest)],check=True)
 print('Reproduced all 19,748 row witnesses',digest)
