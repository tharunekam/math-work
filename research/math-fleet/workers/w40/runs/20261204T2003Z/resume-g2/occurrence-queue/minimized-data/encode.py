"""Emit ordinary Lean Nat literal tables for exact minimized residual cores, all trees and direct proofs."""
from pathlib import Path
from math import comb
from hashlib import sha256
from collections import Counter
import json,sys,lzma
from patch_estimate import configure,bits
from tree_codec import treecodec,lean
from measure import rank
from bundle import delta_page
here=Path(__file__).resolve().parent
class W:
 def __init__(self):self.val=0;self.n=0
 def put(self,v,n):
  assert 0<=v<1<<n
  self.val|=v<<self.n;self.n+=n
 def gamma(self,x):
  k=x.bit_length()-1;self.put(((x-(1<<k))<<(k+1))|(1<<k),2*k+1)
 def choose(self,domain,chosen):
  pos=[j for j,x in enumerate(domain) if x in chosen];n=len(domain);k=len(pos)
  self.gamma(k+1);r=rank(pos,n);self.put(r,bits(n,k))
 def word(self):return (1<<self.n)|self.val
def sn(x):return min(hex(x),str(x),key=len)
def array(name,xs,page=24):
 cs=[];defs=[]
 for n,i in enumerate(range(0,len(xs),page)):
  v=name+str(n);cs.append(v);defs.append('private def '+v+' : Array Nat := '+lean(xs[i:i+page]))
 return '\n'.join(defs)+'\ndef '+name+' := #['+','.join(cs)+']\n'
def pack(xs,w):
 v=1
 for x in reversed(xs):v=(v<<w)|x
 return v
def main():
 mini,trees,units,known,out=map(Path,sys.argv[1:6]);count=int(sys.argv[6]);ms=[set(map(int,x.split())) for x in mini.read_text().splitlines()];lines=[x.split() for x in trees.read_text().splitlines()];ts=[list(map(int,x[4:])) for x in lines]
 ur=[x.split() for x in units.read_text().splitlines()];used={x['i'] for x in json.loads(known.read_bytes())};active=[i for i,x in enumerate(ur) if x[2]!='closed' and (count==988 or i not in used)];assert len(active)==count
 q,groups,plan=configure(ms,active,list(map(len,ts)),2,4)
 src='import Init\nnamespace W40ExactData\n';group_data=[];layout=[];domains=[]
 for g,parts in enumerate(groups):
  for j,p in enumerate(parts):
   n=f'pool{g}_{j}';pages=[delta_page(p[k:k+32]) for k in range(0,len(p),32)];src+='private def '+n+' : List Nat := ['+','.join(map(sn,pages))+']\n';group_data.append(n);layout.append(len(p));domains.append(p)
 assert len(group_data)==8
 src+='def pages := #['+','.join(group_data)+']\ndef sizes : Array Nat := '+lean(layout)+'\n'
 chains={};recs=[]
 for i in range(1899):
  w=W()
  if ur[i][2]=='closed':
   chain=tuple(map(int,ur[i][3:]));ident=chains.setdefault(chain,len(chains));w.put(1,2);w.put(ident,9)
  elif i not in plan:w.put(3,2)
  else:
   gr=plan[i]['g'];par=plan[i]['parent'];mode=plan[i]['mode'];w.put(2*gr,2);w.put(par is not None,1)
   if par is not None:w.put(par,11)
   for k,p in enumerate(groups[gr]):
    if par is not None:w.put(mode[k],1)
    if mode[k]:
     w.choose([x for x in p if x in ms[par]],ms[par]-ms[i]);w.choose([x for x in p if x not in ms[par]],ms[i]-ms[par])
    else:w.choose(p,ms[i])
  recs.append(w.word())
 src+=array('records',recs);src+=array('chains',[pack(row,16) for row in chains],24)
 t,d,h,dt=treecodec(ts,6);src+=array('tapes',t);src+=array('subtrees',d,64);src+=array('symbols',h,48)
 # Explicit coordinates remain in this measurement, independently of the outer routing lookup.
 keys=[int(x[0][1:])+512*int(x[1][1:]) for x in lines];src+='def pairKeys : Array Nat := '+lean([pack(keys[j:j+24],18) for j in range(0,len(keys),24)])+'\n'
 src+='end W40ExactData\n';out.write_text(src);raw=src.encode();storage=Path(sys.argv[7]) if len(sys.argv)>7 else here;storage.mkdir(parents=True,exist_ok=True);p=storage/f'exact{count}.lean.xz';p.write_bytes(lzma.compress(raw,preset=9))
 fields=dict(cases=count,total=1899,verified_direct=911,independent_branch_exempt=988-count,direct_sequences=len(chains),minimized_rows=sum(len(ms[i]) for i in active),source_bytes=len(raw),sha256=sha256(raw).hexdigest(),compressed_bytes=p.stat().st_size,compression_sha256=sha256(p.read_bytes()).hexdigest(),
           input_sha256=sha256(mini.read_bytes()).hexdigest(),tree_sha256=sha256(trees.read_bytes()).hexdigest(),raw_field_bytes={key:len(array(key,v)) for key,v in [('records',recs),('chains',[pack(row,16) for row in chains]),('tapes',t),('subtrees',d),('symbols',h)]})
 (storage/f'exact{count}.json').write_text(json.dumps(fields,indent=2)+'\n');print(fields,flush=True)
if __name__=='__main__':main()
