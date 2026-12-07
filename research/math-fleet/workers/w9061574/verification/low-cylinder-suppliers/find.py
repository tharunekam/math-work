from pathlib import Path
from math import isqrt,gcd
import json
M=5000000;L=41*7207200;B=210*L
pr=bytearray(b'\1')*(M+1);pr[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
 if pr[p]:pr[p*p::p]=b'\0'*((M-p*p)//p+1)
div=[q for q in range(2,42) if pr[q] and not B%q];base=json.loads(Path('../w74-cutoff-native/7735.json').read_text());registered={a[0] for a in base}
rows=[]
for p in range(5,M+1):
 if not pr[p]:continue
 g=gcd(B,p-1)
 if pow(2,g,p)!=1 or pow(3,g,p)!=1:continue
 for q in div:
  while g%q==0 and pow(2,g//q,p)==pow(3,g//q,p)==1:g//=q
 h=g//gcd(g,L)
 if h not in (1,2,3,5,7):continue
 a,b=pow(2,L,p),pow(3,L,p)
 if h==1:normal=None
 elif a==1:normal=[0,1]
 else:normal=[1,next(i for i in range(h) if pow(a,i,p)==b)]
 rows.append([p,g,h,normal,p in registered])
Path('all.json').write_text(json.dumps(rows));print('L',L,'n',len(rows),'input',len(registered))
from collections import Counter
print(Counter((h,reg) for _,_,h,_,reg in rows))
print('outside roster',json.dumps([r for r in rows if not r[-1]])[:14000])
