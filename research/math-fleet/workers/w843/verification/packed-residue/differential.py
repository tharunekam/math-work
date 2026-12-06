"""Compare packed and ordinary residue histograms on every original cutoff-139 leaf."""
from pathlib import Path
import hashlib,json,re,time,zipfile
here=Path(__file__).resolve().parent
origin=here.parent/'cutoff139.zip';raw=origin.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
pairs=lambda v:[(int(a),int(b)) for a,b in re.findall(rb'\((\d+),(\d+)\)',v)]
start=time.monotonic();families=leaves=primes=digits=0;high=0
with zipfile.ZipFile(origin) as arc:
 for name in arc.namelist():
  if not re.fullmatch(r'sources/Kernel139P\d{3}L\d+\.lean',name):continue
  families+=1
  for m in re.finditer(rb'private def (\w+)_phase : Profile := \[([^\n]*)\]\nprivate def \1_sites : Profile := \[([^\n]*)\]\nprivate def \1_caps : Profile := \[([^\n]*)\]',arc.read(name)):
   leaves+=1
   sites=pairs(m[3]);caps=pairs(m[4]);phase=pairs(m[2])
   maximum=sum(w for _,w in sites);bits=maximum.bit_length();radix=1<<bits; mask=radix-1
   assert sum(c for _,c in caps)<maximum<radix
   assert all(1<=s<=414 and all(s%p!=r for p,r in phase) for s,w in sites)
   assert len(set(p for p,r in phase)|set(p for p,c in caps))==34
   full=sum(w<<(bits*s) for s,w in sites)
   for p,c in caps:
    primes+=1;digits+=p
    ordinary=[0]*p;packed=0
    for s,w in sites:
     r=s%p;ordinary[r]+=w;packed+=w<<(bits*r)
    assert packed==full%((1<<(bits*p))-1)
    for r,w in enumerate(ordinary):
     assert w==(packed&mask) and w<=c
     packed >>= bits
    assert packed==0
   high=max(high,bits)
report={'original_zip_sha256':hashlib.sha256(raw).hexdigest(),'modules':families,'complete_certificates':leaves,'prime_histograms':primes,'checked_residue_masses':digits,'largest_radix_bits':high,'wall_seconds':round(time.monotonic()-start,3),'checker':'Independent integer differential; includes an exact direct check of the cyclic radix remainder at every cap. Lean kernel acceptance recorded per module separately.'}
assert leaves==16502
(here/'differential.json').write_text(json.dumps(report,indent=2)+'\n')
print(report)
