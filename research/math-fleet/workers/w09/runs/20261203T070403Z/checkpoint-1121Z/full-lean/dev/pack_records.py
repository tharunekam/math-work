"""Generate the data-equivalent smaller rectangle table and verify Python round trips."""
from pathlib import Path
from math import gcd
import json
from collections import defaultdict
dev = Path(__file__).resolve().parent
own=dev.parent
rows=[json.loads(x) for x in (own.parent/'uniform/group-refs-witness.jsonl').read_text().splitlines()]
src = (own/'FiniteGridRecords.lean').read_text()
out=src.split('def r000')[0]
out += '''/-- One or two base-256 digits encode a small positive ratio entry. -/
private def unpackSmall (x : ℕ) : ℕ × ℕ :=
  if x%256<128 then (x%256,x/256) else (x%128+128*(x/256%256),x/65536)

/-- Successive masses are specified by their reduced integer ratios. -/
private def unpackMasses (fuel first code : ℕ) : Array ℕ :=
  if first=0 then #[] else (List.range (fuel-1)).foldl
    (fun (st : Array ℕ × ℕ) _ =>
      let (num,r) := unpackSmall st.2
      let (den,r') := unpackSmall r
      (st.1.push (st.1.back! * num / den),r')) (#[first],code) |>.1

private def rectangle (g capU capV box u0 ur v0 vr : ℕ) : Record :=
  let h:=box/4096%64
  let w:=box/262144
  ⟨g,box%64,box/64%64,h,w,capU,capV,unpackMasses h u0 ur,
    unpackMasses w v0 vr,decide (u0=0)⟩

'''
def encode(xs):
    if not xs:return [0,0]
    buf=[]
    for a,b in zip(xs,xs[1:]):
        z=gcd(a,b)
        for j in [b//z,a//z]:
            assert 0<j<128*256
            buf.extend([j] if j<128 else [128+j%128,j//128])
    return [xs[0],int.from_bytes(bytes(buf),'little')]
def decode(m,z,h):
    if not m:return []
    xs=[m]
    def take(y):
        return (y%256,y//256) if y%256<128 else (y%128+128*(y//256%256),y//65536)
    for _ in range(h-1):
        p,z=take(z);q,z=take(z);m,rem=divmod(m*p,q);assert not rem;xs.append(m)
    assert not z
    return xs
group=defaultdict(list)
for i,row in enumerate(rows):
    a,c=row['lower']; A,C=row['upper'];h,w=A+1-a,C+1-c;u,v=row['caps']
    box=a+64*(c+64*(h+64*w))
    assert (box%64,box//64%64,box//4096%64,box//262144)==(a,c,h,w)
    us,vs=[row.get(key,[]) for key in ('us','vs')]
    u0,ur=encode(us);v0,vr=encode(vs);assert decode(u0,ur,h)==us and decode(v0,vr,w)==vs
    assert (u0==0)==(row['method']=='pointwise')
    name=f'r{i:03}'; group[row['g']].append(name)
    def z(x):return hex(x) if len(hex(x))<len(str(x)) else str(x)
    out+=f"def {name} := rectangle {row['g']} {u} {v} {z(box)} {z(u0)} {z(ur)} {z(v0)} {z(vr)}\n"
out+='\ndef recordsFor'+src.split('\ndef recordsFor',1)[1]
(dev/'PackedRecordsCandidate.lean').write_text(out)
print('original',len(src.encode()),'candidate',len(out.encode()),'verified',len(rows))
