"""Generate the exact degree-26 chart, using degree22 verified architecture and four-window certificate order."""
from pathlib import Path
from math import gcd
import json,sys,hashlib
receipt,packed,out=map(Path,sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
rec=json.loads(receipt.read_bytes())
seeds=rec["ground"]["survivors"]
positive=rec["physical"]["positive_normalized"]
if str(packed)=="--reconstruct-keys":
    # The chart needs only ordered keys, not the derivative witness bytes.
    # This is a separate arithmetic certificate. The negative index must
    # still establish each key's canonical six-input witness in Lean.
    order=(1<<26)-1
    def canon(x):
        r=x
        for _ in range(25):
            x=2*x%order
            r=min(r,x)
        return r
    singles={canon(s+8191*t) for s in seeds for t in range(8193)
             if gcd(s+8191*t,order)==1}
    reciprocal={min(d,canon(pow(d,-1,order))) for d in singles}
    assert len(singles)==79170 and len(reciprocal)==39586
    assert set(positive)<=singles
    negative=sorted(reciprocal-set(positive))
else:
    raw=packed.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="ae2ae9f3b7223d04ab429f54f686d891a699f9e20ff08a1a4bf8f122a3591d1f"
    negative=[int(r.split()[0]) for r in raw.decode().splitlines() if r.strip()]
assert hashlib.sha256(''.join(f'{d}\n' for d in negative).encode()).hexdigest()==rec["physical"]["negative_key_sha256"]
assert len(seeds)==29 and len(negative)==39573 and len(set(negative))==39573 and len(positive)==25
N=(1<<26)-1
posset=set(positive)
negmap={v:i for i,v in enumerate(negative)}
def seq(xs):return '['+','.join(map(str,xs))+']'
pre='''prelude
import Init
namespace MathFleet.W104.Degree26Chart
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
'''
blocks=[hex(sum(v<<(26*j) for j,v in enumerate(negative[i:i+64]))) for i in range(0,len(negative),64)]
common=pre+f'\ndef positives : List Nat := {seq(positive)}\ndef keyBlocks : Array Nat := #{seq(blocks)}\n'+'''
def readKey (i : Nat) : Nat :=
  ((keyBlocks[i/64]?.getD 0) >>> (26*(i%64))) % 67108864

def keyAt (i : Nat) : Nat := readKey (i%39573)

def tag (word : Array Nat) (t : Nat) : Nat :=
  (((word[t/128]?.getD 0) >>> (21*(t%128))) % (2^21))

def rotated (d c : Nat) : Nat := (2^(c%32)*d)%67108863

def check (d c : Nat) : Bool :=
  decide (Nat.gcd d 67108863 ≠ 1) ||
    (decide (c%32<26) && (decide (rotated d c ≠ 0) &&
      (decide (rotated d c ∈ positives) ||
        (decide (keyAt (c/32) ≠ 0) &&
          (decide (rotated d c = keyAt (c/32)) ||
           decide ((rotated d c * keyAt (c/32))%67108863=1))))))

end MathFleet.W104.Degree26Chart
'''
(out/'Degree26ChartData.lean').write_text(common)
block_count=65
proofs='''import Degree26ChartData
namespace MathFleet.W104.Degree26Chart
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def blockLen (i : Nat) : Nat := if i<64 then 128 else 1

def chartBlock (s : Nat) (word : Array Nat) (i : Nat) : Bool :=
  (List.range (blockLen i)).all (fun k =>
    check (s+8191*(128*i+k)) (tag word (128*i+k)))

theorem from_blocks (s : Nat) (word : Array Nat) (t : Nat) (ht : t<8193)
    (h : ∀ i, i<65 → chartBlock s word i=true) :
    check (s+8191*t) (tag word t)=true := by
  have hi : t/128<65 := by omega
  have hk : t%128<blockLen (t/128) := by
    unfold blockLen
    split <;> omega
  have hgood := List.all_eq_true.mp (h (t/128) hi) (t%128) (List.mem_range.mpr hk)
  have hv : 128*(t/128)+t%128=t := by omega
  simpa only [hv] using hgood

theorem cases65 {P : Nat → Prop}
'''
proofs+=''.join(f'    (h{i} : P {i})\n' for i in range(block_count))
proofs+='    : ∀ i, i<65 → P i\n'+''.join(f'  | {i}, _ => h{i}\n' for i in range(block_count))
proofs+='  | k+65, h => by omega\n\nend MathFleet.W104.Degree26Chart\n'
(out/'Degree26ChartProof.lean').write_text(proofs)
total=direct=inv=pos=0
for seed in seeds:
    codes=[]
    for t in range(8193):
        d=seed+8191*t
        if gcd(d,N)!=1:
            codes.append(0)
            continue
        total+=1
        v=d; vr=pow(d,-1,N); code=None
        for j in range(26):
            if v in posset:
                code=j
                pos+=1
                break
            if v in negmap:
                code=32*negmap[v]+j
                direct+=1
                break
            if vr in negmap:
                code=32*negmap[vr]+j
                inv+=1
                break
            v=v*2%N
            vr=(vr+N if vr&1 else vr)//2
        assert code is not None
        r=(d*(1<<(code%32)))%N
        k=negative[code//32]
        assert r in posset or r==k or r*k%N==1
        codes.append(code)
    word=[hex(sum(c<<(21*t) for t,c in enumerate(codes[i:i+128]))) for i in range(0,len(codes),128)]
    assert len(word)==65
    stem=f'block_{seed}_'
    scope='namespace MathFleet.W104.Degree26Chart\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n'
    end='end MathFleet.W104.Degree26Chart\n'
    (out/f'ChartWord{seed}.lean').write_text('import Degree26ChartProof\n'+scope+f'def word{seed} : Array Nat := #{seq(word)}\n'+end)
    sections=[]
    for k in range(0,block_count,4):
        module=f'Chart{seed}Part{k//4:02d}';sections.append(module)
        partial=f'import ChartWord{seed}\n'+scope
        for i in range(k,min(k+4,block_count)):
            partial+=f'theorem {stem}{i} : chartBlock {seed} word{seed} {i}=true := by decide +kernel\n'
        (out/(module+'.lean')).write_text(partial+end)
    body=''.join('import '+module+'\n' for module in sections)+scope
    body+=f'theorem covers_{seed} (t : Nat) (ht : t<8193) : check ({seed}+8191*t) (tag word{seed} t)=true := by\n'
    body+=f'  apply from_blocks _ _ _ ht\n  exact cases65 (P := fun i => chartBlock {seed} word{seed} i=true)\n'
    body+=''.join('    '+' '.join(stem+str(j) for j in range(k,min(k+8,block_count)))+'\n' for k in range(0,block_count,8))
    body+=f'#print axioms covers_{seed}\n'+end
    (out/f'Chart{seed}.lean').write_text(body)
gather='\n'.join(f'import Chart{x}' for x in seeds)+'\nnamespace MathFleet.W104.Degree26Chart\n'
gather+='def seeds : List Nat := '+seq(seeds)+'\n'
gather+='def word : Nat → Array Nat\n'+''.join(f'  | {s} => word{s}\n' for s in seeds)+'  | _ => #[]\n'
gather+='theorem all_seeds (s t : Nat) (hs : s ∈ seeds) (ht : t<8193) : check (s+8191*t) (tag (word s) t) = true := by\n'
gather+='  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
gather+='  rcases hs with '+'|'.join('rfl' for _ in seeds)+'\n'
gather+=''.join(f'  · exact covers_{s} t ht\n' for s in seeds)
gather+='#print axioms all_seeds\nend MathFleet.W104.Degree26Chart\n'
(out/'Degree26Chart.lean').write_text(gather)
assert (total,pos,direct,inv)==(158340,50,79145,79145)
# The raw cover's rotation-from-key tie order gives 79146/79144;
# this chart rotates the queried exponent first, changing one valid orientation.
print(f'unit rows={total} positive={pos} direct negative={direct} reciprocal negative={inv} unused={len(seeds)*8193-total}')
