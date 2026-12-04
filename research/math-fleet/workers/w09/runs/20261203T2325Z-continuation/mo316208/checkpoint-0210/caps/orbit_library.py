"""Enumerate nonzero-winding orbit tables and their exact entrance masks."""
import argparse,collections,json,subprocess
from search_cap import HERE,tile_library
p=argparse.ArgumentParser();p.add_argument('qs',nargs='+',type=int);p.add_argument('--r',type=int,default=30);p.add_argument('--k',type=int,default=5);p.add_argument('--oddk',type=int,default=6);p.add_argument('--seconds',type=int,default=6);p.add_argument('--quota',type=int,default=800);p.add_argument('--seed',type=int,default=419);p.add_argument('--out',default='/tmp/mo316208-orbit-targets.txt');a=p.parse_args();tiles=[]
for den,lib in [(1,tile_library(a.r,a.k)),(2,[s for s in json.loads((HERE/'fullodd63.json').read_text()) if len(s)<=a.oddk])]:
 for t in lib:
  R=abs(t[-1]);
  for sign in [-1,1]:tiles.append([( (R+sign*d)//den,(R-sign*d)//den) for d in t])
def mask(es):return sum((1<<(2*u))+(2<<(2*v)) for u,v in es)
ct=0;total=0
with open(a.out,'w') as out:
 for q in a.qs:
  rs=[[q,a.seconds,a.quota,a.seed,len(tiles)],*[[len(t),*(v for e in t for v in e)]for t in tiles]];r=subprocess.run([str(HERE/'orbit-library')],input='\n'.join(' '.join(map(str,x)) for x in rs)+'\n',text=True,capture_output=True,check=True);print(r.stderr.rstrip(),flush=True);lines=iter(r.stdout.splitlines());unique=set();nt=0
  for l in lines:
   _,Q,sz=l.split();Q=int(Q);assert Q==q;rows=collections.defaultdict(list);M=0
   for _ in range(int(sz)):
    p,k,*pairs=map(int,next(lines).split());es=tuple(zip(pairs[::2],pairs[1::2]));m=mask(es);rows[p].append((m,es))
    for j in range(-128//q-1,0):M|=(m>>(2*(-p-j*q))) if p+j*q<0 else 0
   x=0
   while M&3==3:M>>=2;x+=1
   start=(M,x%q);path=[];history=[]
   while True:
    first=int(bool(M&1));possible=[(m,es)for m,es in rows[x%q] if not m&M and (m>>first)&1];assert len(possible)==1
    m,es=possible[0];history.append(M);M|=m;old=x
    while M&3==3:M>>=2;x+=1
    path.append((es,x-old));
    if (M,x%q)==start:break
    assert len(path)<=2*q
   assert sum(z for t,z in path)==q
   total+=1
   for i,m in enumerate(history):
    # Different suffixes with the same state can make different terminal routings.
    key=(m,tuple((mask(t),d)for t,d in path[i:]+path[:i]));
    if key in unique:continue
    unique.add(key);nt+=1;seq=path[i:]+path[:i];out.write(f'{m&((1<<64)-1)} {m>>64} {len(seq)}\n')
    for t,d in seq:out.write(' '.join(map(str,[len(t),d,*(v for e in t for v in e)]))+'\n')
  out.flush();ct+=nt;print('entrance words',q,nt,flush=True)
print('all',total,ct,flush=True)
