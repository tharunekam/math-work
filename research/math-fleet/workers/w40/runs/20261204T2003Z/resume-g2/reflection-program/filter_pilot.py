"""Read back every selected 64-group filtered pair and kernel-check an unguided residual."""
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
import json,lzma,re,struct,subprocess,time
HERE=Path(__file__).resolve().parent
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('lean',type=Path);a=p.parse_args()
    w=a.work.resolve();k=64;b=400000;src=w/f'Filter{k}_{b}.lean';body=src.read_text()
    decode=(HERE.parent/'clustered/GroupDecoder.lean.in').read_text().split('private def gaps',1)[1].split('@@GROUPS@@',1)[0]
    code=(HERE/'Filter.lean').read_text().replace('import Init','')
    def run(cmd):
        start=time.monotonic();q=subprocess.run(cmd,cwd=w,capture_output=True,text=True)
        rr=dict(command=cmd,exit=q.returncode,stdout=q.stdout,stderr=q.stderr,seconds=round(time.monotonic()-start,3))
        if q.returncode:raise RuntimeError(rr)
        return rr
    drv=body+'\n'+code+'\nprivate def gaps'+decode+'''
private def word (b : ByteArray) (v : Nat) := (b.push v.toUInt8).push (v>>>8).toUInt8
def main : IO Unit := do
  let filters := (W40Filter.filters.toList.flatten).toArray
  let bundles := W40Bundles64.bundles.map (fun g => g.flatMap unpack)
  let mut i := 0
  let mut b := ByteArray.empty
  for batch in W40Bundles64.trees do
    for e in batch do
      let group := (e>>>18)%64
      for j in W40PairFilter.select filters[i]! bundles[group]! do b := word b j
      b := word b 65535
      i := i+1
  IO.FS.writeBinFile "filtered-sets.bin" b
'''
    driver=w/'FilterReadback.lean';driver.write_text(drv)
    l=str(a.lean.resolve());nr=run([l,'-j1','-s','131072','--run',driver.name])
    out=(w/'filtered-sets.bin').read_bytes()
    expect=b''.join(struct.pack('<H',int(v)) for s in (w/f'fg{k}_{b}.txt').read_text().splitlines() for v in [*s.split(),65535])
    assert expect==out
    g=int((w/'i64.txt').read_text().split()[191]);group=re.search(r'(?m)^private def group'+str(g)+r' : List Nat := (.+)$',body).group(1)
    masks=[z for chunk in re.findall(r'(?m)^private def s\d+ : List Nat := \[(.*?)\]$',body) for z in chunk.split(',')]
    assert len(masks)==1899
    nids=len((w/f'fg{k}_{b}.txt').read_text().splitlines()[191].split())
    org=(HERE/'NumericPilot.lean').read_text()
    pilot=org.replace('namespace W40NumericPilot','\n'+code+'\nnamespace W40FilteredPilot').replace('end W40NumericPilot','end W40FilteredPilot').replace('axioms W40NumericPilot','axioms W40FilteredPilot')
    pilot=re.sub(r'(?m)^private def pages : List Nat := .+$','private def pages : List Nat := '+group,pilot)
    pilot=pilot.replace('def ids := pages.flatMap unpack','def ids := W40PairFilter.select '+masks[191]+' (pages.flatMap unpack)')
    path=HERE/'FilteredPilot.lean';path.write_text(pilot);(w/path.name).write_text(pilot)
    kr=run([l,'-j1','-DElab.async=false','-s','131072','-o','FilteredPilot.olean',path.name]);arc=HERE/'Filter64_400000.lean.xz';arc.write_bytes(lzma.compress(src.read_bytes()))
    rec=dict(pairs=1899,groups=64,source_bytes=src.stat().st_size,source_sha256=sha256(src.read_bytes()).hexdigest(),
             archive_sha256=sha256(arc.read_bytes()).hexdigest(),selected_u16_stream_bytes=len(out),selected_u16_stream_sha256=sha256(out).hexdigest(),
             native_full_readback=nr,kernel_pilot=kr,pilot_pair=[26,263],pilot_group=g,filtered_clause_count=nids,
             pilot_source_sha256=sha256(path.read_bytes()).hexdigest(),object_sha256=sha256((w/'FilteredPilot.olean').read_bytes()).hexdigest())
    (HERE/'filter-readback-pilot.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main()
