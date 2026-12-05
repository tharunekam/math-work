from pathlib import Path
from fractions import Fraction
import hashlib,json

def load(p):
 rows=set()
 for line in Path(p).read_text().splitlines():
  a=list(map(int,line.split())); e=tuple(sorted(zip(a[1::2],a[2::2])))
  assert len(e)==a[0] and len({x+y for x,y in e})==1 and len({abs(y-x) for x,y in e})==len(e) and sum((Fraction(1,y-x) for x,y in e),Fraction())==0 and e not in rows
  rows.add(e)
 return rows
r=load('independent48.txt');assert r==load('all48-0.txt');out=[]
for m in range(2,49,2):
 a={e for e in r if all(0<=x<m and 1<=y<=m for x,y in e)}; b=load(f'all{m}-0.txt');assert a==b
 out.append(dict(M=m,rows=len(a),sha256=hashlib.sha256(Path(f'all{m}-0.txt').read_bytes()).hexdigest()))
Path('independent-enumeration.json').write_text(json.dumps(out,indent=2)+'\n');print('exact integer independent rows',len(r),'all 24 models match')
