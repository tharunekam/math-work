"""Optimize the order and integer representation of the explicit learned-clause literals."""
from collections import defaultdict,Counter
from heapq import heapify,heappop,heappush
from hashlib import sha256
import json,random,sys
from reason_codec import trace
from memo_cut import rice
from render import HERE,table
from array_tables import convert

def greedy(clauses,tie,seed):
 inv=defaultdict(list);cnt=Counter()
 for i,s in enumerate(clauses):
  for a in s: inv[a].append(i);cnt[a]+=1
 n=len(cnt);rnd=random.Random(seed);rand={a:rnd.random() for a in cnt}
 def t(a):
  if tie==0:return (-a,)
  if tie==1:return (a,)
  if tie==2:return (len(inv[a]),-a)
  if tie==3:return (-len(inv[a]),a)
  return (rand[a],)
 heap=[(f,t(a),a) for a,f in cnt.items()];heapify(heap);remaining=set(range(len(clauses)));out=[]
 while cnt:
  c,_,a=heappop(heap)
  if cnt.get(a)!=c:continue
  del cnt[a];out.append(a)
  for i in inv[a]:
   if i not in remaining:continue
   remaining.remove(i)
   for b in clauses[i]:
    if b in cnt:
     cnt[b]-=1;heappush(heap,(cnt[b],t(b),b))
 return out[::-1]

def main(mode):
 rows,n,ng,hs=trace(mode);clauses=[set(r) for r in rows[n:]]
 freq=Counter(v for s in clauses for v in s);models={}
 models['freq']=sorted(freq,key=lambda j:(-freq[j],j))
 for i in range(8):models['reverse'+str(i)]=greedy(clauses,i,112+i)
 out=[];w=HERE/(mode+'-flat1');w.mkdir(exist_ok=True);best=10**9
 for method,ids in models.items():
  rank={v:i for i,v in enumerate(ids)};ordered=[sorted(rank[v] for v in s) for s in clauses]
  rw=max(ids).bit_length();mapping=table('ranks',[sum(v<<(rw*i) for i,v in enumerate(ids[j:j+32])) for j in range(0,len(ids),32)])
  def make(params):
   ws=[];codes=[]
   bits=(len(params)-1).bit_length()
   for row in ordered:
    variants=[(rice(row,k),k) for k in params]
    (v,k)=min(variants,key=lambda z:z[0].bit_length())
    ws.append((v<<bits)+params.index(k));codes.append(k)
   data=convert(mapping+table('learned',ws))
   reader='def mask (j : Nat) := '+('decode '+str(params[0])+' '+str(max(map(len,ordered)))+' (learnedRead j) 0 0' if not bits else 'let w := learnedRead j\n  let shift := '+str(params[0])+'+(w &&& '+str((1<<bits)-1)+')\n  decode shift '+str(max(map(len,ordered)))+' (w >>> '+str(bits)+') 0 0')
   assert len(params)==1 or params==list(range(params[0],params[0]+len(params)))
   s='import Init\nnamespace W386Learned\n'+data+f'''
def phys (j : Nat) := (ranksRead (j >>> 5) >>> ({rw}*(j &&& 31))) &&& {(1<<rw)-1}
def decode (k : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, f => f
  | t+1, v, prev, f =>
    if v ≤ 1 then f else
    let q := (v ^^^ (v+1)).log2
    let tail := v >>> (q+1)
    let r := prev+(q <<< k)+(tail % (1 <<< k))
    decode k t (tail >>> k) r (f ||| (1 <<< phys r))
'''+reader+'\nend W386Learned\n'
   return s,ws,codes,bits
  for pars in ([4],[5],[3,4],[4,5],[2,3,4,5],[3,4,5,6],[1,2,3,4,5,6,7,8]):
   s,ws,codes,bits=make(pars);sc=len(s.encode());out.append((sc,method,pars))
   if sc<best:
    for i,(enc,k) in enumerate(zip(ws,codes)):
     z=enc>>bits;prev=0;dst=set()
     while z>1:
      u=(z^(z+1)).bit_length()-1;v=z>>(u+1);prev+=(u<<k)+(v%(1<<k));dst.add(ids[prev]);z=v>>k
     assert dst==clauses[i]
    best=sc;(w/'LearnedOpt.lean').write_text(s)
    (w/'learned-optimization.json').write_text(json.dumps(dict(mode=mode,bytes=sc,method=method,parameters=pars,rows=len(clauses),source_sha256=sha256(s.encode()).hexdigest(),checked_all=True),indent=2)+'\n')
  print(method,min(x[0] for x in out if x[1]==method),'best',best,flush=True)
 (w/'learned-all.json').write_text(json.dumps(sorted(out),indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
