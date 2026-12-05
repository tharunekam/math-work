"""Select packed block lengths from ordinary numeric tables while directly checking every lookup."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,sys
from render import HERE,select
import reason_codec as rc
from ordered_groups import orders

def table(name,vals,span):
 groups=[]
 for a in range(0,len(vals),span):
  vs=vals[a:a+span];widths=[v.bit_length() for v in vs];w=max(widths);offset=[0]
  for k in widths:offset.append(offset[-1]+k)
  sw=offset[-1].bit_length()
  if w*len(vs)<=offset[-1]+sw*len(offset):tag=w;start=[w*i for i in range(len(vs))]
  else:tag=65536+sw+(sum(v<<(i*sw) for i,v in enumerate(offset))<<5);start=offset
  z=sum(v<<t for v,t in zip(vs,start))
  for i,v in enumerate(vs):
   if tag<65536:k=i*tag;b=tag
   else:
    shift=(tag-65536)%32;swl=(tag-65536)>>(5+i*shift);mask=(1<<shift)-1;k=swl&mask;b=((swl>>shift)&mask)-k
   assert ((z>>k)%(1<<b))==v
  groups.append((tag,z))
 # The assigned table covers only its finite index set. Clamping preserves the previous terminal group convention.
 blocks=[];lines=[]
 for j in range(0,len(groups),16):
  key=f'{name}Page{j//16}';gs=groups[j:j+16];blocks.append((j,key+' q'))
  ix='q' if j==0 else f'(q-{j})'
  if len(gs)==1:
   g,z=gs[0];lines.append(f'private def {key} (_q : Nat) : Nat × Nat := ({hex(g)},{hex(z)})');continue
  ix=f'(min {ix} {len(gs)-1})'
  if len({g for g,z in gs})==1:
   lit=','.join(hex(z) for _,z in gs)
   body=f'({hex(gs[0][0])},(#[{lit}] : Array Nat).getD {ix} 0)'
  else:
   lit=','.join('('+hex(g)+','+hex(z)+')' for g,z in gs)
   body=f'(#[{lit}] : Array (Nat × Nat)).getD {ix} (0,0)'
  lines.append(f'private def {key} (q : Nat) : Nat × Nat := '+body)
 bits=span.bit_length()-1
 lines.extend([f'def {name}Read (i : Nat) : Nat :=',f'  let q := i >>> {bits}',f'  let k := i &&& {span-1}',
         '  match '+select(blocks)+' with','  | (tag,word) =>','    if tag < 65536 then (word >>> (tag*k)) % (1 <<< tag) else',
         '    let metaCode := tag-65536','    let stride := metaCode % 32','    let offsets := metaCode >>> (5+stride*k)',
         '    let mask := (1 <<< stride)-1','    let start := offsets &&& mask','    let width := ((offsets >>> stride) &&& mask)-start',
         '    (word >>> start) % (1 <<< width)'])
 return '\n'.join(lines)+'\n'

def main(mode):
 rows,n,ng,h=rc.trace(mode);hs=orders(mode,h)
 st,first,rules,d=rc.compress(hs);p=HERE/(mode+'-flat1');res=[];best=10**9
 # Retain the smallest exact alternative separately for each table.
 for root in (6,7,8):
  for low in (5,6,7,8):
   specs={}
   def choose(name,vs):
    variants=[(t,table(name,vs,t)) for t in (8,16,32,64)]
    span,s=min(variants,key=lambda kv:len(kv[1].encode()));specs[name]=span
    return s
   rc.table=choose
   s,stats=rc.code_stream(st,first,rules,d,low,root)
   t='import Init\nnamespace W386Pools\n'+s+'end W386Pools\n'
   size=len(t.encode());res.append((size,low,root,specs))
   if size<best:
    best=size;(p/'HintOpt.lean').write_text(t)
    (p/'hint-optimization.json').write_text(json.dumps(dict(bytes=best,low=low,root=root,spans=specs,sha256=sha256(t.encode()).hexdigest(),learned=len(hs)),indent=2)+'\n')
   print(low,root,size,best,flush=True)
 (p/'hint-all.json').write_text(json.dumps(sorted(res),indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
