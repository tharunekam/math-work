"""Generate exact kernel arithmetic for all 688149 normalized degree-30 slots."""
import json
from math import gcd
from pathlib import Path
import sys

data,out = map(Path,sys.argv[1:])
packet = Path(__file__).resolve().parent.parent
out.mkdir(exist_ok=True,parents=True)
seeds=[x[0] for x in json.loads((packet/"ground15.json").read_text())["seeds"]]
seed10=[r[0] for r in json.loads((packet/"ground10.json").read_text())["seeds"]]
pass10={d*2**k%1023 for d in seed10 for k in range(10)}
pos=json.loads((data/"coverage.json").read_text())["positive_dyadic_classes"]
neg=list(map(int,(data/"negative-keys.txt").read_text().split()))
idx={d:i for i,d in enumerate(neg)}
assert len(pos)==17 and len(neg)==27217 and len(idx)==27217
M=1073741823
header="prelude\nimport Init\n"
ns="namespace MathFleet.W104.Degree30Chart\nset_option maxRecDepth 120000\nset_option maxHeartbeats 120000000\n"
end="end MathFleet.W104.Degree30Chart\n"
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
base+="def seeds10 : List Nat := "+seq(seed10)+"\n"
base+="def passes10 (d : Nat) : Bool := (List.range 16).any fun k => decide ((2^k*(d%1023))%1023∈seeds10)\n"
base+="def keyBlocks : Array Nat := #"+seq(packed(neg[i:i+64],30) for i in range(0,len(neg),64))+"\n"
base+="""
def readKey (i : Nat) : Nat := ((keyBlocks[i/64]?.getD 0) >>> (30*(i%64))) % 1073741824
def keyAt (i : Nat) : Nat := readKey (i%27217)
def shift (c : Nat) : Nat := (c/4)%32
def rotated (d c : Nat) : Nat := (2^(shift c)*d)%1073741823

def check (d c : Nat) : Bool :=
  if c=0 then (decide (Nat.gcd d 1073741823≠1) || (!passes10 d)) else
  decide (shift c<30) && (decide (rotated d c≠0) &&
  ((decide (c%4=1) && decide (rotated d c∈positives)) ||
  (decide (keyAt (c/128)≠0) &&
  ((decide (c%4=2) && decide (rotated d c=keyAt (c/128))) ||
   (decide (c%4=3) && decide (rotated d c*keyAt (c/128)%1073741823=1))))))

def tag (word t : Nat) : Nat := (word >>> (23*t)) % 8388608
def blockLen (g : Nat) : Nat := if g<512 then 64 else 1
def chartBlock (seed g word : Nat) : Bool :=
  (List.range (blockLen g)).all (fun k => check (seed+32767*(64*g+k)) (tag word k))

def select (words : Array Nat) (t : Nat) : Nat := tag (words[t/64]?.getD 0) (t%64)

theorem from_blocks (s : Nat) (words : Array Nat) (t : Nat) (ht : t<32769)
    (h : ∀ g, g<513 → chartBlock s g (words[g]?.getD 0)=true) :
    check (s+32767*t) (select words t)=true := by
  have hg : t/64<513 := by omega
  have hk : t%64<blockLen (t/64) := by
    unfold blockLen
    split <;> omega
  have hgood := List.all_eq_true.mp (h (t/64) hg) (t%64) (List.mem_range.mpr hk)
  have he : 64*(t/64)+t%64=t := by omega
  simpa only [he,select] using hgood
"""
put("Degree30ChartData",base+cases(513)+end)
posset=set(pos)
counts=[0,0,0,0]
for s in seeds:
    codes=[]
    for t in range(32769):
        d=s+32767*t
        if gcd(d,M)!=1 or d%1023 not in pass10:
            counts[0]+=1;codes.append(0);continue
        r=d;ri=pow(d,-1,M)
        for j in range(30):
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
    put(f"Chart30Word{s}",f"import Degree30ChartData\n"+ns+f"def words{s} : Array Nat := #"+seq(words)+"\n"+end)
    parts=[]
    for k in range(0,513,8):
        m=f"Chart30S{s}P{k//8:02d}";parts.append(m)
        text=f"import Chart30Word{s}\n"+ns
        for g in range(k,min(k+8,513)):
            text+=f"theorem check_{s}_{g} : chartBlock {s} {g} (words{s}[{g}]?.getD 0)=true := by decide +kernel\n"
        put(m,text+end)
    text="".join(f"import {m}\n" for m in parts)+ns
    text+=f"theorem covers_{s} (t : Nat) (ht : t<32769) : check ({s}+32767*t) (select words{s} t)=true := by\n"
    text+=f"  apply from_blocks _ _ _ ht\n  exact cases513 (P := fun g => chartBlock {s} g (words{s}[g]?.getD 0)=true)\n"
    text+=args(list(range(513)),lambda g:f"check_{s}_{g}")
    put(f"Chart30S{s}",text+end)
text="".join(f"import Chart30S{s}\n" for s in seeds)+ns
text+="def seeds : List Nat := "+seq(seeds)+"\n"
text+="def words : Nat → Array Nat\n"+"".join(f"  | {s} => words{s}\n" for s in seeds)+"  | _ => #[]\n"
text+="theorem all_seeds (s t : Nat) (hs : s∈seeds) (ht : t<32769) : check (s+32767*t) (select (words s) t)=true := by\n"
text+="  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hs\n"
text+="  rcases hs with "+"|".join("rfl" for s in seeds)+"\n"
text+="".join(f"  · exact covers_{s} t ht\n" for s in seeds)
put("Degree30Chart",text+"#print axioms all_seeds\n"+end)
assert sum(counts)==688149 and counts[1]==34 and sum(counts[1:])==108900
print(dict(nonunit=counts[0],named=counts[1],direct=counts[2],inverse=counts[3]),flush=True)
