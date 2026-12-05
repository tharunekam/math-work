"""Bound the largest closed arithmetic replay by emitting certified cross-block clauses."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import gzip,json,re,sys
D=Path(__file__).resolve().parent
from inputs import original
from encoding import table
def blocks(source,cnf,trace,group):
 s=source.read_text();ids,_,ls,base=original(cnf,trace);ix={v:i for i,v in enumerate(ids)};count=len(ls)-base
 future={len(ls)-1};width=max(v for row in ls for v in row).bit_length()
 for k,line in enumerate(gzip.open(trace,'rt')):
  ns=list(map(int,line.split()));z=ns.index(0,1);hs=[ix[j] for j in ns[z+1:-1]]
  future.update(j for j in hs if j>=base and (j-base)//group!=k//group)
 words=[];size=0;max_lits=0
 for i,lits in enumerate(ls[base:],start=base):
  w=0
  if i in future:
   w=1;size+=len(lits);max_lits=max(max_lits,len(lits))
   for x in reversed(lits): w=(w<<width)|x
  words.append(w)
 a=s.index('namespace W140PureReplay');b=s.index('namespace W93Proof',a)
 s=s[:a]+(D/'Blocks.lean.in').read_text()+'\n'+s[b:]
 a=s.index('set_option maxHeartbeats 0 in',s.index('def source (i : Nat)'));b=s.index('end W93Proof',a)
 data='\n'.join(table('frontier',words,96))+'\n'
 data+=f'''def decodeFrontier : Nat → Nat → W134Resolution.Clause
  | 0, _ => (0,0)
  | k+1, w =>
    if w ≤ 1 then (0,0) else
    let x := w % {1<<width}
    let c := decodeFrontier k (w >>> {width})
    let bit := 1 <<< (x / 2)
    if x % 2 = 1 then (c.1 ||| bit, c.2) else (c.1, c.2 ||| bit)
def expected (i : Nat) : W134Resolution.Clause :=
  if i < {base} then source i else
    let w := frontierRead (i - {base})
    if w = 0 then W134Resolution.taut else decodeFrontier {max_lits} w
'''
 for k in range(0,count,group):
  n=min(group,count-k);start=k+base
  data+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block{start} : W126Blocks.checked {start} {n} expected parents = true := by decide +kernel
'''
 data+=f'''theorem unsat (v : W134Resolution.Valuation)
    (inputs : ∀ i, i < {base} → W93Rup.Satisfied (fun l => v (l / 2) = decide (l % 2 = 1)) (db i)) :
    False := by
  have p0 : W126Blocks.PrefixGood v expected {base} := by
    intro i hi
    obtain ⟨l,hm,hv⟩ := inputs i hi
    simpa only [expected, if_pos hi] using
      (W134Resolution.encode_sat v hm hv : W134Resolution.Sat v (source i))
'''
 plen=0
 for k in range(0,count,group):
  n=min(group,count-k);start=k+base
  data+=f'  have p{k+n} := W126Blocks.extend p{k} block{start}\n';plen=k+n
 data+=f'''  have hf := p{plen} {len(ls)-1} (by decide)
  have he : expected {len(ls)-1} = (0,0) := by decide +kernel
  rw [he] at hf
  exact W134Resolution.empty_unsat _ hf
'''
 return s[:a]+data+s[b:],dict(block_size=group,cross_block_rows=len(future),cross_literals=size,max_cross_length=max_lits,bits_per_literal=width)
if __name__=='__main__':
 p=ArgumentParser()
 for a in ['source','cnf','trace','out']:p.add_argument(a,type=Path)
 p.add_argument('--group',type=int,default=128)
 a=p.parse_args();s,m=blocks(a.source,a.cnf,a.trace,a.group);a.out.write_text(s);print(json.dumps(m|dict(bytes=a.out.stat().st_size,sha256=sha256(a.out.read_bytes()).hexdigest()),indent=2))
