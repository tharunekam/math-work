from hashlib import sha256
from pathlib import Path
import sys
from collections import Counter,defaultdict
N=2187
lt=[[sum(((a//d+b//d)%3)*d for d in [1,3,9,27]) for b in range(81)]for a in range(81)]
def plus(a,b):return lt[a%81][b%81]+81*lt[a//81][b//81]
nv=[plus(a,a) for a in range(N)]
def rep(x):return min(x,nv[x])
def arms(a,s):return tuple(sorted(set([a,rep(plus(a,s)),rep(plus(nv[a],s))])))
def main():
 w=Path(sys.argv[1]);initial=dict(tuple(map(int,l.split())) for l in (w/'native-initial.txt').read_text().splitlines())
 for t in map(int,sys.argv[2:]):
  oldmask=(w/'forbidden.raw').read_bytes()
  full=(w/f'projected-plane-{t}.bin').read_bytes()
  delta=(w/f'projected-new-{t}.bin').read_bytes()
  assert len(oldmask)==len(full)==len(delta)==597872
  signed=dict(initial)
  for d in arms(41,t):assert signed.setdefault(d,t)==t
  def has(m,x,s):
   i=x*N+s;return bool(m[i>>3] & (1<<(i&7)))
  def eligible(a,s):
   if a<=0 or rep(a)!=a:return False
   ds=arms(a,s)
   if 0 in ds or (s and len(ds)!=3):return False
   return all(d not in signed or signed[d]==s for d in ds)
  fresh=defaultdict(list)
  count=Counter()
  for i,byte in enumerate(delta):
   if not byte:continue
   for j in range(8):
    if not byte>>j&1:continue
    a,s=divmod(8*i+j,N);assert has(full,a,s) and not has(oldmask,a,s)
    count['raw']+=1
    if eligible(a,s):
     ds=arms(a,s)
     if any(has(oldmask,d,s) for d in ds):continue
     if any(has(full,d,s) and not has(delta,d,s) for d in ds):continue
     fresh[ds,s].append(a)
     count['viable_cells']+=1
  assert all(sorted(xs)==list(ds) for (ds,s),xs in fresh.items())
  print(t,dict(count),len(fresh),'families','short',sum(s==0 for ds,s in fresh),'example',list(fresh)[:5],'full',sha256(full).hexdigest(),'difference',sha256(delta).hexdigest(),flush=True)
if __name__=='__main__':main()
