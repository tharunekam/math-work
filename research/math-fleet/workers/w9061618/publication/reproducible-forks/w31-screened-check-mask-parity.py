"""Read the exact screened W31 H1 and independently reconstruct its finite masks."""
import hashlib
import json
from pathlib import Path
import re
here=Path(__file__).resolve().parent
fixture_path=here.parent.parent/'stock-recovered/local-packets/fixture.json'
src=here/'fixed.lean'
raw=src.read_bytes()
s=raw.decode()
obj=json.loads(fixture_path.read_bytes())
reference={m['m']:m for m in obj['masks']}
masks=re.search(r'def masks : List .*? := \[([^\]]+)\]',s).group(1)
masks=[(int(q),int(m)) for q,m in re.findall(r'\((\d+),(\d+)\)',masks)]
assert len(masks)==len(set(q for q,m in masks))==len(reference)==25
assert all(m==int(reference[q]['old']) for q,m in masks)
stride=int(re.search(r'def stride : ℕ := (\d+)',s)[1])
width=int(re.search(r'def width : ℕ := (\d+)',s)[1])
bits=0
checked=[]
for label,q,mask,inv,packed in re.findall(r'def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),(0x[0-9a-fA-F]+)⟩',s):
 q,mask,inv,packed=int(q),int(mask),int(inv),int(packed,16)
 assert int(label)==q and mask==dict(masks)[q] and (stride*inv)%q==1
 period=sum(((mask >> ((stride*i)%q)) & 1)<<i for i in range(q))
 target=width+q
 repeated=period*((1<<(q*((target+q-1)//q)))-1)//((1<<q)-1)
 assert packed==repeated% (1<<target),q
 bits+=target
 checked.append(q)
assert len(checked)==20 and not ({667,1237,331}&set(checked))
assert not re.search(r'\bclip(?:667|1237|331)\b|namespace SierpinskiFused',s)
result={'source_git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'source_sha256':hashlib.sha256(raw).hexdigest(),'fixture_sha256':hashlib.sha256(fixture_path.read_bytes()).hexdigest(),'masks_equal_original':len(masks),'basis_conductors':checked,'basis_bits_rebuilt':bits,'stride':stride,'width':width,'corrupted_conductors_in_this_encoding':[]}
(here/'mask-parity.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
