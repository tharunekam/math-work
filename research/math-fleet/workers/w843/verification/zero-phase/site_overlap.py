"""Measure exact repeated support and bucket profiles before adding proof-level sharing."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json,re
base=Path(__file__).resolve().parent;source=base.parent/'cutoff139.zip'
assert sha256(source.read_bytes()).hexdigest()=='11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
hist={x:Counter() for x in ['sites','support','weight_multiset','phase_prime_set','cap_prime_set','modulo_shape','prime_membership','cap_pairs','weighted_orbit','support_orbit']}
records=sample_count=avoid_checks=cap_count=0
fingerprint=lambda b:sha256(b).digest()
with ZipFile(source) as z:
 for name in z.namelist():
  if not re.fullmatch(r'sources/Kernel139P\d{3}L\d+\.lean',name):continue
  for m in re.finditer(rb'private def (\w+)_phase : Profile := \[([^\n]*)\]\nprivate def \1_sites : Profile := \[([^\n]*)\]\nprivate def \1_caps : Profile := \[([^\n]*)\]',z.read(name)):
   ph,ss,cc=[[(int(a),int(b)) for a,b in re.findall(rb'\((\d+),(\d+)\)',s)] for s in (m[2],m[3],m[4])]
   assert len(dict(ss))==len(ss); sites=sorted(ss); reflected=sorted((415-a,b) for a,b in ss)
   assert all(1<=a<=414 for a,b in ss)
   pr=tuple(p for p,r in ph); cap=tuple(p for p,c in cc);sup=tuple(a for a,b in sites);sup_ref=tuple(a for a,b in reflected)
   rows={'sites':tuple(sites),'support':sup,'weight_multiset':tuple(sorted(b for a,b in ss)),'phase_prime_set':pr,'cap_prime_set':cap,'modulo_shape':(pr,cap),'prime_membership':tuple(sorted(pr+cap)), 'cap_pairs':tuple(cc),'weighted_orbit':min(tuple(sites),tuple(reflected)),'support_orbit':min(sup,sup_ref)}
   for k,v in rows.items():hist[k][fingerprint(repr(v).encode())]+=1
   records+=1;sample_count+=len(ss);avoid_checks+=len(ss)*len(ph);cap_count+=len(cc)
assert records==16502 and cap_count==419689
out={'original_sha256':sha256(source.read_bytes()).hexdigest(),'leaves':records,'sites':sample_count,'avoid_comparisons':avoid_checks,'cap_rows':cap_count,'distinct':{k:len(c) for k,c in hist.items()},'maximum_reuse':{k:max(c.values()) for k,c in hist.items()},'status':'Exact source-shape census. No change to the ordinary-kernel certificate.'}
(base/'site-overlap.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
