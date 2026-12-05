"""Certify W140 unordered-parent resolution in blocks using sparse certified boundary clauses."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re,sys,json,gzip
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'reproduce'))
from encoding import table
from inputs import original

def make(src,cnf,trace,block_kernel,g):
    original_source=src.read_text();ids,_,ls,b=original(cnf,trace)
    n=len(ls)-b;position={x:i for i,x in enumerate(ids)}
    cross={len(ls)-1}
    with gzip.open(trace,'rt') as f:
        for k,l in enumerate(f):
            t=list(map(int,l.split()))
            for v in t[t.index(0,1)+1:-1]:
                i=position[v]
                if i>=b and (i-b)//g!=k//g:cross.add(i)
    width=max(x for row in ls for x in row).bit_length()
    maxlen=max(len(ls[j]) for j in cross)
    rank=[];data=[];slotmask=0;offset=0
    for i,cs in enumerate(ls[b:]):
        if i%16==0:slotmask=0;offset=len(data)
        if i+b in cross:
            word=1
            for v in reversed(cs):word=(word<<width)|v
            data.append(word);slotmask|=1<<(i%16)
        if i%16==15 or i==n-1:rank.append((offset<<16)|slotmask)
    source=original_source;first=source.index('/-- Bound-checked prior-row access.')
    last=source.index('namespace W93Proof',first);source=source[:first]+'end W140PureReplay\n\n'+source[last:]
    kernel=block_kernel.read_text().replace('W126Blocks','W140Blocks')
    kernel=kernel.replace('derive (readPrior start expected a) (parents (start+k)).reverse','W140PureReplay.consequence (readPrior start expected a) (parents (start+k))')
    kernel=kernel.replace('derive_sat (readPrior_sat hp ih) _','W140PureReplay.consequence_sat (readPrior_sat hp ih) _')
    source=source.replace('namespace W93Proof\n',kernel+'\nnamespace W93Proof\n',1)
    # Numeric resolution uses signed bitsets; the W93 list-literal involution was
    # only needed by its original RUP checker.
    source=source[:source.index('theorem opposite (h : Coloring)')]+source[source.index('def units : List W40Rules.Unit'):]
    source=re.sub(r'^def opp \(l : Nat\) : Nat := [^\n]+\n','',source,flags=re.M)
    head=source.index('set_option maxHeartbeats 0 in',source.index('def source (i : Nat)'));tail=source.index('end W93Proof',head)
    txt='\n'.join(table('boundRank',rank,64))+'\n'+'\n'.join(table('boundWords',data,64))+'\n'
    pops=sum(p.bit_count() <<(4*p) for p in range(256))
    txt+=f'''def popSmall (x : Nat) := ({hex(pops)} >>> (4*x)) % 16
def boundaryWord (i : Nat) : Nat :=
  let w := boundRankRead (i / 16)
  let mask := w % 65536
  let pos := i % 16
  if mask.testBit pos then
    let bits := mask % (1 <<< pos)
    boundWordsRead ((w >>> 16) + popSmall (bits % 256) + popSmall (bits / 256))
  else 0
def decodeFrontier : Nat → Nat → W134Resolution.Clause
  | 0, _ => (0,0)
  | k+1, w =>
    if w ≤ 1 then (0,0) else
    let x := w % {1<<width}
    let c := decodeFrontier k (w >>> {width})
    let bit := 1 <<< (x / 2)
    if x % 2 = 1 then (c.1 ||| bit, c.2) else (c.1, c.2 ||| bit)
def expected (i : Nat) : W134Resolution.Clause :=
  if i < {b} then source i else
    let w := boundaryWord (i - {b})
    if w = 0 then W134Resolution.taut else decodeFrontier {maxlen} w
'''
    for k in range(0,n,g):
        start=b+k;z=min(n-k,g)
        txt+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block{start} : W140Blocks.checked {start} {z} expected parents = true := by decide +kernel
'''
    txt+=f'''theorem unsat (v : W134Resolution.Valuation)
    (inputs : ∀ i, i < {b} → W93Rup.Satisfied (fun l => v (l / 2) = decide (l % 2 = 1)) (db i)) :
    False := by
  have p0 : W140Blocks.PrefixGood v expected {b} := by
    intro i hi
    obtain ⟨l,hm,hv⟩ := inputs i hi
    simpa only [expected, if_pos hi] using
      (W134Resolution.encode_sat v hm hv : W134Resolution.Sat v (source i))
'''
    for k in range(0,n,g):
        z=min(n-k,g)
        txt+=f'  have p{k+z} := W140Blocks.extend p{k} block{b+k}\n'
    txt+=f'''  have hf := p{n} {len(ls)-1} (by decide)
  have he : expected {len(ls)-1} = (0,0) := by decide +kernel
  rw [he] at hf
  exact W134Resolution.empty_unsat _ hf
'''
    source=source[:head]+txt+source[tail:]
    # All geometric input obligations are retained; use independent groups of 128.
    i=source.index('def source0 :');i=source.rindex('set_option maxRecDepth',0,i)
    z=source.index('theorem finiteOutcome',i)
    gs=128;groups=[]
    for first in range(0,b,gs):
        last=min(b,first+gs)
        groups.append(f"source{first}.down")
    def tree(xs):
        if len(xs)==1:return xs[0]
        m=len(xs)//2
        return f"(sourceJoin {tree(xs[:m])} {tree(xs[m:])})"
    geometries=''.join(f"set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source{first} : PLift (SourceSlice {first} {min(b,first+gs)}) := ⟨sourceChecked (n := {min(gs,b-first)}) (by decide +kernel)⟩\n" for first in range(0,b,gs))
    source=source[:i]+geometries+source[z:]
    pre=source.index('exact fun i hi => sourceSound',i)
    q=source.index('((sourceJoin',pre)
    rid=source.index(' i (Nat.zero_le i) hi)',q)
    source=source[:q]+'('+tree(groups)+source[rid:]
    return source,dict(group=g,learned=n,boundary_rows=len(cross),boundary_literals=sum(len(ls[j]) for j in cross))
if __name__=='__main__':
    p=ArgumentParser()
    for k in ['source','cnf','trace','kernel','out']:p.add_argument(k,type=Path)
    p.add_argument('--group',type=int,default=512);a=p.parse_args()
    s,m=make(a.source,a.cnf,a.trace,a.kernel,a.group);a.out.write_text(s)
    print(json.dumps(m|dict(bytes=len(s.encode()),sha256=sha256(s.encode()).hexdigest()),indent=2))
