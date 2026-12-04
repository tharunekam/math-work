"""Reconstruct a genuine positive far-out row on the same two axes and test its exact third class."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import gzip,subprocess,sys
sys.set_int_max_str_digits(0)
h=Path(__file__).resolve().parent;sys.path.insert(0,str(h.parent))
from weighted_completion_verify import mul,rc
d={9:349043376293530,10:137006962414679910}
def ratio(r,line,n):
 p=tuple(map(F,line.split()[1:3]));x,y=mul(p,n);return (36*d[r]+y)/(36*d[r]-y)
def select(r,n):
 for i,line in enumerate((h/f'seeds{r}.tsv').read_text().splitlines()):
  q=ratio(r,line,n)
  if q>0 and q!=1:
   return i,line,q
 raise ArithmeticError('no positive control seed')
def run(exe):
 i,l,r=select(9,11);j,v,s=select(10,13);t=r*s;assert t!=1
 D=t.numerator**3+t.denominator**3;f=h/'control-class.txt';f.write_text(str(D)+'\n')
 (h/'control9.tsv').write_text(l+'\n');(h/'control10.tsv').write_text(v+'\n')
 with (h/'control.out').open('w') as o,(h/'control.log').open('w') as e:subprocess.run([exe,'control9.tsv','control10.tsv','11','13',str(D),'40'],cwd=h,stdout=o,stderr=e,check=True)
 hits=[]
 for s0 in (h/'control.out').read_text().splitlines():
  a,m,b,n,inv=map(int,s0.split());assert (a,b)==(0,0)
  u=ratio(9,l,m);v0=ratio(10,v,n);v0=1/v0 if inv else v0
  for u,v0 in [(u,v0),(1/u,1/v0)]:
   raw=(F(1),u,u*v0);sc=[rc((1+u**3)/d[9]),rc((u**3+(u*v0)**3)/d[10]),rc((1+(u*v0)**3)/D)]
   if all(q is not None for q in sc) and min(raw)>0 and len(set(raw))==3:hits.append((m,n,inv,raw))
 assert len(hits)==2 and all(t[:3]==(11,13,0) for t in hits)
 data=''.join(' '.join(map(str,k[3]))+'\n' for k in hits).encode()
 with (h/'control_rows.txt.gz').open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as z:z.write(data)
 print('selected seed indices',i,j,'odd multipliers 11 13; positive exact reciprocal rows',len(hits),'third-class representative bits',D.bit_length(),'uncompressed roots SHA256',sha256(data).hexdigest())
if __name__=='__main__':run(sys.argv[1])
