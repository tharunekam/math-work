"""Build a complete file of explicitly decoded learned masks and bounded local propagation."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,sys,shutil,os,subprocess
from reason_codec import trace
from memo_cut import rice
from render import HERE,table,checks

def generate(mode,width):
    rows,n,ng,hs=trace(mode);last=len(rows)-1
    ls=[set(r) for r in rows[n:]];freq=Counter(t for s in ls for t in s)
    ids=sorted(freq,key=lambda t:(-freq[t],t));rank={t:i for i,t in enumerate(ids)}
    rw=max(ids).bit_length();k=4
    mapping=table('ranks',[sum(v<<(rw*i) for i,v in enumerate(ids[j:j+32])) for j in range(0,len(ids),32)])
    words=[rice(sorted(rank[z] for z in s),k) for s in ls]
    for i,s in enumerate(ls):
        z=words[i];prev=0;decoded=[]
        while z>1:
            q=(z^(z+1)).bit_length()-1;z>>=q+1
            prev+=(q<<k)+(z%2**k);z>>=k;decoded.append(ids[prev])
        assert set(decoded)==s and len(decoded)==len(s)
    q=HERE/f'{mode}-flat{width}';q.mkdir(exist_ok=True)
    s='import Init\nnamespace W386Learned\n'+mapping+table('learned',words)+f"""
def phys (j : Nat) := (ranksRead (j >>> 5) >>> ({rw}*(j &&& 31))) &&& {(1<<rw)-1}
def decode : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, f => f
  | t+1, v, prev, f =>
    if v ≤ 1 then f else
    let q := (v ^^^ (v+1)).log2
    let tail := v >>> (q+1)
    let r := prev+(q <<< {k})+(tail &&& {(1<<k)-1})
    decode t (tail >>> {k}) r (f ||| (1 <<< phys r))
def mask (j : Nat) := decode {max(map(len,ls))} (learnedRead j) 0 0
end W386Learned
"""
    (q/'FlatLearned.lean').write_text(s)
    hints=HERE/f'{mode}-groups{width}.lean';baserec=json.loads((HERE/(mode+'-ordered-groups.json')).read_text())[str(width)]
    assert sha256(hints.read_bytes()).hexdigest()==baserec['sha256']
    shutil.copyfile(hints,q/'FlatHints.lean')
    base=f'''import FlatLearned
import FlatHints
import Basis
import OrderedPool
namespace W386Flat
open W386Sweep
def lits (j : Nat) := if j < {ng} then W386Source.sourceLiterals (W386Source.descriptor j) else W386FixedLex.ls (j-{ng})
def db (j : Nat) := if j < {n} then encode (lits j) else W386Learned.mask (j-{n})
def hints (j : Nat) := W386Pools.reasonLocal (j-{n})
def good (j : Nat) := W386Ordered.run db j {width} (hints j) (db j)
def Slice (a b : Nat) := ∀ j, a ≤ j → j < b → good j = true
def cert (a n : Nat) (ok : ((List.range n).all fun k => good (a+k)) = true := by decide +kernel) :
    PLift (Slice a (a+n)) := by
  refine ⟨?_⟩
  intro j lo hi
  have hm : j-a ∈ List.range n := List.mem_range.mpr (by omega)
  have v := List.all_eq_true.mp ok (j-a) hm
  have e : a+(j-a)=j := by omega
  simpa only [e] using v
def merge {{a b c : Nat}} (p : PLift (Slice a b)) (q : PLift (Slice b c)) : PLift (Slice a c) :=
  ⟨fun j lo hi => by
    by_cases h : j < b
    · exact p.down j lo h
    · exact q.down j (Nat.le_of_not_lt h) hi⟩
end W386Flat
'''
    (q/'FlatBase.lean').write_text(base)
    blocks,tr=checks(list(range(n,last+1)),16,lambda a,k:f'def p{a} := cert {a} {k}','merge')
    solve=f'''import FlatBase
namespace W386Flat
{blocks}
theorem checked (j : Nat) (lo : {n} ≤ j) (hi : j ≤ {last}) : good j = true :=
  {tr}.down j lo (by omega)
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (W386Sweep.opp l))
    (h : ∀ j, j < {n} → W386Sweep.Holds p (db j)) : False :=
  W386Ordered.replay hop db hints {width} {n} {last} h checked (by decide +kernel)
end W386Flat
'''
    (q/'FlatAll.lean').write_text(solve)
    probeids=sorted({n,n+1,n+len(hs)//2,last,n+max(range(len(hs)),key=lambda i:len(hs[i]))})
    (q/'manifest.json').write_text(json.dumps(dict(mode=mode,width=width,base=n,geom=ng,last=last,probes=probeids,
        components={p.name:{'sha256':sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size} for p in q.glob('*.lean')}),indent=2)+'\n')
    print(mode,width,[(p.name,p.stat().st_size) for p in q.glob('*.lean')],flush=True)
if __name__=='__main__':generate(sys.argv[1],int(sys.argv[2]))
