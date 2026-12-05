"""Bounded differential coding of explicit learned masks, using physically verified symmetric differences."""
from pathlib import Path
import hashlib,json,sys
from collections import Counter
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from render import table
from reason_codec import trace
from memo_cut import rice
from array_tables import convert

def bits(x):
    a=[]
    while x:
        t=x&-x;a.append(t.bit_length()-1);x-=t
    return a

def encode(rows,width,depth,cap=9):
    freq=Counter(x for s in rows for x in s);ids=sorted(freq,key=lambda t:(-freq[t],t));rank={v:i for i,v in enumerate(ids)}
    mask=[sum(1<<rank[x] for x in set(row)) for row in rows]
    codes=[];raws=[];height=[];parents=[];largest=0;w=width.bit_length()-1
    def word(v):return rice(bits(v),4)
    for i,s in enumerate(mask):
        solo=word(s);best=(solo.bit_length()+1,0,0,solo,s)
        low=max(0,i-width)
        choices=[j for j in range(low,i) if height[j]<depth];choices.sort(key=lambda j:(s^mask[j]).bit_count())
        for j in choices[:cap]:
            diff=s^mask[j];z=word(diff);cost=z.bit_length()+w+1
            cand=(cost,height[j]+1,i-j,z,diff)
            if cand[:3]<best[:3]:best=cand
        _,h,d,z,diff=best
        largest=max(largest,diff.bit_count());height.append(h);parents.append(d);raws.append(z)
        encoded=2*z if d==0 else (((z<<w)+(d-1))*2+1)
        codes.append(encoded)
    recovered=[]
    for i,c in enumerate(codes):
        has=c&1;r=c>>1;parent=0
        if has:
            d=(r%(1<<w))+1;r>>=w
            assert 0<d<=i;parent=recovered[i-d]
        v=0;prev=0
        while r>1:
            q=(r^(r+1)).bit_length()-1;r>>=q+1
            prev+=(q<<4)+(r&15);r>>=4
            v|=1<<prev
        recovered.append(parent^v)
        assert recovered[-1]==mask[i]
    rw=max(ids).bit_length()
    header=table('ranks',[sum(v<<(rw*j) for j,v in enumerate(ids[i:i+32])) for i in range(0,len(ids),32)])
    header+=table('learned',codes)
    src='import Init\nnamespace W386Learned\n'+header+f"""
def phys (j : Nat) := (ranksRead (j >>> 5) >>> ({rw}*(j &&& 31))) &&& {(1<<rw)-1}
def decode : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, f => f
  | t+1, v, prev, f =>
    if v ≤ 1 then f else
    let q := (v ^^^ (v+1)).log2
    let tail := v >>> (q+1)
    let r := prev+(q <<< 4)+(tail &&& 15)
    decode t (tail >>> 4) r (f ||| (1 <<< phys r))
def readMask : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    let c := learnedRead i
    let z := c >>> 1
    if c &&& 1 = 0 then decode {largest} z 0 0 else
    let prior := i-((z &&& {width-1})+1)
    (decode {largest} (z >>> {w}) 0 0) ^^^ readMask n prior
def mask (i : Nat) := readMask {depth+1} i
end W386Learned
"""
    src=convert(src);rec=dict(bytes=len(src.encode()),bound=width,depth=depth,used=sum(v!=0 for v in parents),mean=sum(height)/len(rows),largest=largest)
    return src,rec
if __name__=='__main__':
    mode=sys.argv[1];rows,n,ng,h=trace(mode);result=[]
    for width,depth in [(16,1),(32,1),(64,1),(32,2),(64,2),(128,1),(128,2),(256,2)]:
        s,r=encode(rows[n:],width,depth);result.append(r);r['sha256']=hashlib.sha256(s.encode()).hexdigest();print(r,flush=True)
        out=Q/'whole'/'delta';out.mkdir(exist_ok=True);(out/f'd{depth}w{width}.lean').write_text(s);(out/'verified.json').write_text(json.dumps(result,indent=2)+'\n')
