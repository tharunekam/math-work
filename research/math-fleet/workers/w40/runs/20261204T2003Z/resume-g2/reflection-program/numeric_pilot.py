"""Independently check all unstaged search masks and the faster unguided kernel pilot."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json,struct,subprocess,time
HERE=Path(__file__).resolve().parent
DRIVER='''import NumericSearch
private def emit : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | n+1,m,b =>
    let j := if m=0 then 65535 else (m ^^^ (m &&& (m-1))).log2
    emit n (m &&& (m-1)) ((b.push j.toUInt8).push (j>>>8).toUInt8)
def main : IO Unit := do
  let mut data := ByteArray.empty
  for i in [0:35748] do data := emit 4 (W40NumericSearch.smallMask i) data
  IO.FS.writeBinFile "search-masks.bin" data
'''
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('cnf',type=Path);p.add_argument('lean',type=Path)
    a=p.parse_args();w=a.work.resolve();l=str(a.lean.resolve())
    def run(cmd):
        t=time.monotonic();r=subprocess.run(cmd,cwd=w,text=True,capture_output=True)
        record=dict(command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=round(time.monotonic()-t,3))
        if r.returncode:raise RuntimeError(record)
        return record
    (w/'NumericReadback.lean').write_text(DRIVER)
    native=run([l,'-j1','--run','NumericReadback.lean'])
    expected=bytearray()
    for ln in a.cnf.read_text().splitlines()[1:]:
        lits=list(map(int,ln.split()[:-1])); bits=sorted(2*(abs(i)-1)+(i>0) for i in lits)
        expected.extend(struct.pack('<HHHH',*(bits+[65535]*(4-len(bits)))))
    got=(w/'search-masks.bin').read_bytes();assert len(got)==35748*8 and expected==got
    text=(HERE/'Unguided.lean').read_text().replace('import InferProgram','import NumericSearch').replace('W40Unguided','W40NumericPilot').replace('verified : accepts','verified : W40NumericSearch.accepts').replace(':= W40ProgramSearch.target verified',':= W40NumericSearch.target verified')
    f=HERE/'NumericPilot.lean';f.write_text(text);(w/f.name).write_text(text)
    kernel=run([l,'-j1','-DElab.async=false','-s','131072','-o','NumericPilot.olean',f.name])
    rec=dict(reference_sha256=sha256(a.cnf.read_bytes()).hexdigest(),all_masks_sha256=sha256(got).hexdigest(),masks=35748,
             pilot_pair=[26,263],group_size=1017,explicit_reasons=0,native=native,kernel=kernel,
             source_sha256=sha256(text.encode()).hexdigest(),numeric_source_sha256=sha256((HERE/'NumericSearch.lean').read_bytes()).hexdigest(),
             olean_sha256=sha256((w/'NumericPilot.olean').read_bytes()).hexdigest())
    (HERE/'numeric-pilot.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main()
