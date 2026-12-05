"""Generate exact kernel arithmetic for all 213005 normalized degree-28 slots."""
import json
from math import gcd
from pathlib import Path
import sys

data,out = map(Path,sys.argv[1:])
packet = Path(__file__).resolve().parent.parent
out.mkdir(exist_ok=True,parents=True)
seeds=[x[0] for x in json.loads((packet/"ground14.json").read_text())["seeds"]]
pos=json.loads((data/"coverage.json").read_text())["positive_dyadic_classes"]
neg=list(map(int,(data/"negative-keys.txt").read_text().split()))
idx={d:i for i,d in enumerate(neg)}
assert len(pos)==3 and len(neg)==20384 and len(idx)==20384
M=268435455
header="prelude\nimport Init\n"
ns="namespace MathFleet.W104.Degree28Chart\nset_option maxRecDepth 120000\nset_option maxHeartbeats 120000000\n"
end="end MathFleet.W104.Degree28Chart\n"
def put(name,text): (out/(name+".lean")).write_text(text)
def seq(xs): return "["+",".join(map(str,xs))+"]"
def packed(xs,w): return hex(sum(v<<(w*i) for i,v in enumerate(xs)))
def cases(n):
    p=f"theorem cases{n} {{P : Nat → Prop}}\n"
    p+="".join(f"    (h{i} : P {i})\n" for i in range(n))
    p+=f"    : ∀ i, i<{n} → P i\n"
    p+="".join(f"  | {i}, _ => h{i}\n" for i in range(n))
    return p+f"  | k+{n}, h => by omega\n"
def args(indices, form):
    return "".join("    "+" ".join(form(j) for j in indices[k:k+8])+"\n" for k in range(0,len(indices),8))
base=header+ns+"def positives : List Nat := "+seq(pos)+"\n"
base+="def keyBlocks : Array Nat := #"+seq(packed(neg[i:i+64],28) for i in range(0,len(neg),64))+"\n"
base+="""
def readKey (i : Nat) : Nat := ((keyBlocks[i/64]?.getD 0) >>> (28*(i%64))) % 268435456
def keyAt (i : Nat) : Nat := readKey (i%20384)
def shift (c : Nat) : Nat := (c/4)%32
def rotated (d c : Nat) : Nat := (2^(shift c)*d)%268435455

def check (d c : Nat) : Bool :=
  if c=0 then (decide (Nat.gcd d 268435455≠1) || decide (d%15∈([1,2,4,8]:List Nat))) else
  decide (shift c<28) && (decide (rotated d c≠0) &&
  ((decide (c%4=1) && decide (rotated d c∈positives)) ||
  (decide (keyAt (c/128)≠0) &&
  ((decide (c%4=2) && decide (rotated d c=keyAt (c/128))) ||
   (decide (c%4=3) && decide (rotated d c*keyAt (c/128)%268435455=1))))))

def tag (word t : Nat) : Nat := (word >>> (23*t)) % 8388608
def blockLen (g : Nat) : Nat := if g<256 then 64 else 1
def chartBlock (seed g word : Nat) : Bool :=
  (List.range (blockLen g)).all (fun k => check (seed+16383*(64*g+k)) (tag word k))

def select (words : Array Nat) (t : Nat) : Nat := tag (words[t/64]?.getD 0) (t%64)

theorem from_blocks (s : Nat) (words : Array Nat) (t : Nat) (ht : t<16385)
    (h : ∀ g, g<257 → chartBlock s g (words[g]?.getD 0)=true) :
    check (s+16383*t) (select words t)=true := by
  have hg : t/64<257 := by omega
  have hk : t%64<blockLen (t/64) := by
    unfold blockLen
    split <;> omega
  have hgood := List.all_eq_true.mp (h (t/64) hg) (t%64) (List.mem_range.mpr hk)
  have he : 64*(t/64)+t%64=t := by omega
  simpa only [he,select] using hgood
"""
put("Degree28ChartData",base+cases(257)+end)
posset=set(pos)
counts=[0,0,0,0]
for s in seeds:
    codes=[]
    for t in range(16385):
        d=s+16383*t
        if gcd(d,M)!=1 or d%15 in [1,2,4,8]:
            counts[0]+=1;codes.append(0);continue
        r=d;ri=pow(d,-1,M)
        for j in range(28):
            if r in posset:
                flag=1; i=0;break
            if r in idx:
                flag=2;i=idx[r];break
            if ri in idx:
                flag=3;i=idx[ri];break
            r=2*r%M
            ri=(ri+M if ri&1 else ri)//2
        else: raise ValueError(d)
        c=128*i+4*j+flag
        assert c<(1<<23) and (r in posset or r==neg[i] or (neg[i]*r)%M==1)
        counts[flag]+=1
        codes.append(c)
    words=[packed(codes[k:k+64],23) for k in range(0,len(codes),64)]
    put(f"Chart28Word{s}",f"import Degree28ChartData\n"+ns+f"def words{s} : Array Nat := #"+seq(words)+"\n"+end)
    parts=[]
    for k in range(0,257,8):
        m=f"Chart28S{s}P{k//8:02d}";parts.append(m)
        text=f"import Chart28Word{s}\n"+ns
        for g in range(k,min(k+8,257)):
            text+=f"theorem check_{s}_{g} : chartBlock {s} {g} (words{s}[{g}]?.getD 0)=true := by decide +kernel\n"
        put(m,text+end)
    text="".join(f"import {m}\n" for m in parts)+ns
    text+=f"theorem covers_{s} (t : Nat) (ht : t<16385) : check ({s}+16383*t) (select words{s} t)=true := by\n"
    text+=f"  apply from_blocks _ _ _ ht\n  exact cases257 (P := fun g => chartBlock {s} g (words{s}[g]?.getD 0)=true)\n"
    text+=args(list(range(257)),lambda g:f"check_{s}_{g}")
    put(f"Chart28S{s}",text+end)
text="".join(f"import Chart28S{s}\n" for s in seeds)+ns
text+="def seeds : List Nat := "+seq(seeds)+"\n"
text+="def words : Nat → Array Nat\n"+"".join(f"  | {s} => words{s}\n" for s in seeds)+"  | _ => #[]\n"
text+="theorem all_seeds (s t : Nat) (hs : s∈seeds) (ht : t<16385) : check (s+16383*t) (select (words s) t)=true := by\n"
text+="  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hs\n"
text+="  rcases hs with "+"|".join("rfl" for s in seeds)+"\n"
text+="".join(f"  · exact covers_{s} t ht\n" for s in seeds)
put("Degree28Chart",text+"#print axioms all_seeds\n"+end)
assert sum(counts)==213005 and counts[1]==6 and sum(counts[1:])==81536
print(dict(nonunit=counts[0],named=counts[1],direct=counts[2],inverse=counts[3]),flush=True)
