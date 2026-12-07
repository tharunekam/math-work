"""Retain source links of the 699 short hypotheses that already hold on the bare incidence ledger."""
import argparse,base64,hashlib,json,mmap,struct,zlib
from pathlib import Path
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(s):return zlib.decompress(base64.b64decode(s))
def add(a,b):return sum(v*((a//v+b//v)%3) for v in (1,3,9,27,81,243,729))
opp=[add(i,i) for i in range(N)]
def direction(a,b):return min(add(a,opp[b]),add(b,opp[a]))
def read(p):return json.loads(p.read_bytes())
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ('geometry','bare_repo','classes','signed109','destination'):p.add_argument(n,type=Path)
 a=p.parse_args();a.destination.mkdir(exist_ok=True,parents=True)
 F=bytearray()
 for start in (0,1150,2300,3450):
  j=read(a.bare_repo/'short-domain'/f'bare-physical-flags-{start}.json');b=dec(j['flags_zlib_base64']);assert sha(b)==j['sha256'];F.extend(b)
 overlay=read(a.bare_repo/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
 for i in overlay['new_exterior_indices']:assert F[i]!=1;F[i]=2
 assert sha(F)=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
 (a.destination/'bare.u8').write_bytes(F)
 fd=a.classes.open('rb');mm=mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ);K=memoryview(mm).cast('I')
 assert sha(mm)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
 native=dict(tuple(map(int,l.split())) for l in a.signed109.read_bytes().splitlines())
 assert sha(a.signed109.read_bytes())=='797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635' and len(native)==109
 pe=read(a.geometry/'host-supply/global-short/all-positive-23839.json');tr=dec(pe['proof_tsv_zlib_base64']);assert sha(tr)==pe['proof_sha256']
 cases={};tot=0
 for line in tr.splitlines():
  w=iter(line.split());k,_checks,gains=map(int,(next(w),next(w),next(w)));assert next(w)==b'P' and int(next(w))==gains and k%N==0
  sites=[tuple(int(next(w)) for _ in range(2)) for _ in range(gains)];all_edges=[tuple(int(next(w)) for _ in range(6)) for i in range(int(next(w)))];assert next(w,None) is None
  facts={**native,k//N:0}
  assert k//N not in native
  kept=[];all_sites={i for pair in sites for i in pair}
  for m,x,y,z,t,src in all_edges:
   if all(facts.get(d)==t for d in (direction(x,y),direction(y,z),direction(z,x))):
    assert t==add(x,add(y,z));kept.append((m,x,y,z,t));all_sites.update((m*N+x,m*N+y,m*N+z,src))
  parent={};anchor={K[i]:i for i in sorted(all_sites) if F[i]==1}
  def root(i):
   q=K[i]
   while q in parent:q=parent[q]
   return q
  active=[];pending=kept.copy()
  while pending:
   rest=[];moved=False
   for m,x,y,z,t in pending:
    cx,cy,cz=[root(m*N+v) for v in (x,y,z)]
    if cx not in anchor:rest.append((m,x,y,z,t));continue
    if cy!=cz:
     active.append([m,x,y,z,t,anchor[cx]]);parent[cz]=cy
     if cz in anchor and cy not in anchor:anchor[cy]=anchor[cz]
     moved=True
   if not moved:break
   pending=rest
  gained=[[i,anchor[root(i)]] for i in sorted({v for v,j in sites}) if root(i) in anchor and F[i]!=1]
  assert all(F[v]==0 and F[src]==1 for v,src in gained)
  cases[k]=dict(replayed_links=active,new_positives=gained,old_foreground_gains=len(sites))
  tot+=len(gained)
 raw=json.dumps(cases,separators=(',',':')).encode();out=dict(condition='Bare specimen 323 and the specified short only',source_proof_tsv_sha256=sha(tr),bare_flags_sha256=sha(F),bare_class_sha256=sha(mm),original_signed_entries_sha256=sha(a.signed109.read_bytes()),gained_incidences=tot,source_shorts=len(cases),source_preserved_links=sum(len(v['replayed_links']) for v in cases.values()),trace_json_sha256=sha(raw),trace_json_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode())
 (a.destination/'bare-positive-sites.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(len(cases),tot,out['source_preserved_links'],sha(raw))
if __name__=='__main__':main()
