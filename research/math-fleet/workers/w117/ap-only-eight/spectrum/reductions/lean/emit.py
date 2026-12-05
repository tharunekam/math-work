"""Generate authentic indexed AP words and signed-guard proofs against the checked W02 PureCut compiler."""
from pathlib import Path
from hashlib import sha256
import array,gzip,json,sys
folder,number,out=sys.argv[1:];folder=Path(folder);out=Path(out);key=int(number)
j=json.loads((folder/f'{key}.json').read_bytes()); assert j['exit']==20 and j['id']==key
raw=gzip.decompress((folder/f'{key}.u16.gz').read_bytes());assert sha256(raw).hexdigest()==j['raw_sha256']
a=array.array('H');a.frombytes(raw)
if sys.byteorder!='little':a.byteswap()
codes=[x+278*(d-1) for d in range(1,18) for x in range(278-16*d)]+[8191]
assert len(codes)==2279
w=[codes[i-1] for i in a]
chunks=[]
for i in range(0,len(w),32):
 n=1
 for v in reversed(w[i:i+32]):n=n*8192+v
 chunks.append(hex(n))
lst=lambda xs:'['+','.join(map(str,xs))+']'
rs=[x-1 for x in j['guard'] if x>0];bs=[-x-1 for x in j['guard'] if x<0]
s=f'''import SignedReplay

namespace W117Guard{key}
open GreenHitting W117SignedReplay
set_option maxRecDepth 200000
set_option maxHeartbeats 160000000
def reds : List Nat := {lst(rs)}
def blues : List Nat := {lst(bs)}
def tape : List Nat := {lst(chunks)}
theorem checked : visit 96 (seedState reds blues) tape = some [] := by decide +kernel

theorem excluded {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) (hi : initial.OK f)
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False :=
  noSeedModel hn hp hi reds blues tape 96 checked hr hb

end W117Guard{key}
#print axioms W117Guard{key}.checked
#print axioms W117Guard{key}.excluded
'''
(out/f'W117Guard{key}.lean').write_text(s)
