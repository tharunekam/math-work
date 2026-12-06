"""Measure every original sampled weight before choosing the radix for exact certificate conversion."""
import hashlib,json,re,zipfile
from pathlib import Path
here=Path(__file__).resolve().parent
original=here.parent/'cutoff139.zip'
assert hashlib.sha256(original.read_bytes()).hexdigest()=='11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
count=0;high=(0,'');highcap=0;too_big=0;families={};candidates=[]
with zipfile.ZipFile(original) as z:
 for fn in z.namelist():
  if not re.fullmatch(r'sources/Kernel139P\d{3}L\d+\.lean',fn):continue
  s=z.read(fn)
  for m in re.finditer(rb'private def (\w+)_sites : Profile := \[([^\n]*)\]\nprivate def \1_caps : Profile := \[([^\n]*)\]',s):
   n=m[1].decode();ws=list(map(int,re.findall(rb',([0-9]+)\)',m[2])));cs=list(map(int,re.findall(rb',([0-9]+)\)',m[3])))
   assert ws and cs and sum(ws)>sum(cs)
   count+=1;total=sum(ws);high=max(high,(total,n));highcap=max(highcap,max(cs));too_big+=total>=65536
   bits=total.bit_length();families[bits]=families.get(bits,0)+1
   if n=='blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r6':candidates.append({'weight':total,'current_too_small':total>=65536,'maximum_cap':max(cs)})
assert count>15000 and candidates
result={'certificates':count,'highest_weight':high,'highest_cap':highcap,'counts_by_minimum_binary_radix_bits':families,'at_least_65536':too_big,'original_source_sha256':hashlib.sha256(original.read_bytes()).hexdigest(),'held_out_residue_6':candidates}
(here/'weight-census.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
