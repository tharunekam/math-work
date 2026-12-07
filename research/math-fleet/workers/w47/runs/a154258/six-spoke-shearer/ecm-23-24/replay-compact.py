from target2_refine import *
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
# Run in inherited targeted archive working directory with these files and
# uniform-22-23's three cap tables. The receipt pins the input and raw output.
for name in ('m1-bounds.json','extra-bounds.json','large-bounds.json'):
 for r in json.load(open(name)):
  k=frozenset(r['S']);v=list(R[k]);i=int(r['m']==3);assert v[i]==r['old'];v[i]=r['new'];R[k]=tuple(v)
baseR=R.copy();baseJ={k:v.copy() for k,v in J.items()}
for r in json.load(open('ecm-exact-caps.json')):
 k=frozenset(r['S']);i=r['m']==3;v=list(R[k]);v[i]=min(v[i],r['cap']);R[k]=tuple(v)
for p in (0,1):
 bases=(0,3) if p==0 else (1,2,4,5)
 for r in json.load(open('ecm-explicit-incidence.json')):
  t=tuple(r['S']);a,b=t
  for F in ((a,),(b,),t):
   d=prod(F);v=J[p,t,F];w=[0,0,0]
   for prime,m,whole,part in r['rows']:
    data=whole if len(F)==2 else part[str(F[0])]
    for i in ((0,1) if m==1 else (2,)):
     delta=d-max(data[k][i] for k in bases);assert delta>=0;w[i]+=delta
   for i in range(3):v[i]=max(v[i],w[i])
   x,y=R[frozenset(t)];assert all(z>=0 for z in (x*d-v[0],x*d-v[1],y*d-v[2]))
newR=R.copy();newJ={k:v.copy() for k,v in J.items()}
src=Path('verify_22_23.py').read_text();assert 'assert k in (21+p,22+p)' in src
exec(src.split('if __name__==')[0].replace('assert k in (21+p,22+p)','assert k in (21+p,22+p,23+p)'),globals())
def update(b):
 R.clear();R.update(newR if b else baseR);J.clear();J.update({k:v.copy() for k,v in (newJ if b else baseJ).items()})
def run(line):
 p,u,F,a,b,n=line.split();p=int(p);u=tuple(map(int,u.split(',')));F=tuple(map(int,F.split(',')));n=int(n)
 update(False);old=solve(p,u,F,23+p);assert Fraction(old['minimum'])==Fraction(a)
 update(True);new=solve(p,u,F,23+p);assert Fraction(new['minimum'])==Fraction(b)
 if n:assert verify(new)==n
 return dict(parity=p,U=u,free=F,old_min=a,new_min=b,record=new if n else None)
if __name__=='__main__':
 with ProcessPoolExecutor(4) as ex:out=list(ex.map(run,open('choices.txt')))
 data=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
 assert sha256(data).hexdigest()=='4fa717d4ebb11b27e34984e0eca938c37e4091f03d51a91d1362b5731b065fc6'
 Path('live-next-ecm-results.json').write_bytes(data)
 print('PASS exact 56-row replay')
