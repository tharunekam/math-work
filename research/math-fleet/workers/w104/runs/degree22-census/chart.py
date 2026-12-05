"""Generate kernel-decidable finite arithmetic over the 31 admissible degree-11 seeds."""
from pathlib import Path
from math import gcd
import csv,gzip,sys
base,packed,positives,out=map(Path,sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
with base.open() as f: seeds=[int(r['d']) for r in csv.DictReader(f) if r['uniformity_or_lower_bound'] in ('2','4')]
with gzip.open(packed,'rt') as f: negative=[int(r['d']) for r in csv.DictReader(f)]
with positives.open() as f: positive=[int(r['d']) for r in csv.DictReader(f)]
assert len(seeds)==31 and len(negative)==10561 and len(positive)==21
N=(1<<22)-1
posset=set(positive)
negmap={v:i for i,v in enumerate(negative)}
def seq(xs):return '['+','.join(map(str,xs))+']'
pre='''prelude
import Init
namespace MathFleet.W104.Degree22Chart
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
'''
blocks=[hex(sum(v<<(22*j) for j,v in enumerate(negative[i:i+64]))) for i in range(0,len(negative),64)]
common=pre+f'\ndef positives : List Nat := {seq(positive)}\ndef keyBlocks : Array Nat := #{seq(blocks)}\n'+'''
def readKey (i : Nat) : Nat :=
  (((keyBlocks[i/64]?.getD 0) >>> (22*(i%64))) % 4194304

def keyAt (i : Nat) : Nat := readKey (i%10561)

def tag (word t : Nat) : Nat := (word >>> (24*t)) % (2^24)

def rotated (d c : Nat) : Nat := (2^(c%32)*d)%4194303

def check (d c : Nat) : Bool :=
  decide (Nat.gcd d 4194303 ≠ 1) ||
    (decide (c%32<22) && (decide (rotated d c ≠ 0) &&
      (decide (rotated d c ∈ positives) ||
        (decide (keyAt (c/32) ≠ 0) &&
          (decide (rotated d c = keyAt (c/32)) ||
           decide ((rotated d c * keyAt (c/32))%4194303=1))))))

end MathFleet.W104.Degree22Chart
'''
(out/'Degree22ChartData.lean').write_text(common)
total=direct=inv=pos=0
for seed in seeds:
    codes=[]
    for t in range(2049):
        d=seed+2047*t
        if gcd(d,N)!=1:
            codes.append(0)
            continue
        total+=1
        v=d; vr=pow(d,-1,N); code=None
        for j in range(22):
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
    word=sum(c<<(24*t) for t,c in enumerate(codes))
    (out/f'Chart{seed}.lean').write_text(f"""import Degree22ChartData
namespace MathFleet.W104.Degree22Chart
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
def word{seed} : Nat := {hex(word)}
theorem covers_{seed} : (List.range 2049).all (fun t => check ({seed}+2047*t) (tag word{seed} t))=true := by decide +kernel
#print axioms covers_{seed}
end MathFleet.W104.Degree22Chart
""")
gather='\n'.join(f'import Chart{x}' for x in seeds)+'\nnamespace MathFleet.W104.Degree22Chart\n'
gather+='def seeds : List Nat := '+seq(seeds)+'\n'
gather+='def word : Nat → Nat\n'+''.join(f'  | {s} => word{s}\n' for s in seeds)+'  | _ => 0\n'
gather+='theorem all_seeds (s t : Nat) (hs : s ∈ seeds) (ht : t<2049) : check (s+2047*t) (tag (word s) t) = true := by\n'
gather+='  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
gather+='  rcases hs with '+'|'.join('rfl' for _ in seeds)+'\n'
gather+=''.join(f'  · exact List.all_eq_true.mp covers_{s} t (List.mem_range.mpr ht)\n' for s in seeds)
gather+='#print axioms all_seeds\nend MathFleet.W104.Degree22Chart\n'
(out/'Degree22Chart.lean').write_text(gather)
assert total==2*21142 and pos==2*21
print(f'unit rows={total} positive={pos} direct negative={direct} reciprocal negative={inv} unused={len(seeds)*2049-total}')
