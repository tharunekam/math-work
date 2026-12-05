"""Read all bundle pages, pair labels and signed split trees back from emitted Lean."""
from pathlib import Path
from hashlib import sha256
import argparse,json,lzma,struct,subprocess,time
HERE=Path(__file__).resolve().parent
DRIVER='''
private def word (out : ByteArray) (v : Nat) := (out.push v.toUInt8).push (v >>> 8).toUInt8

private def unTree : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | f+1, w, out =>
    if w ≤ 1 then out else if w%2=0 then unTree f (w>>>1) (word out 0)
    else
      let v := (w >>> 2)%1024
      unTree f (w>>>12) (word out (2*v+(w>>>1)%2))

def main : IO Unit := do
  let mut groups := ByteArray.empty
  for g in W40BundlesKK.bundles do
    for page in g do
      for i in unpack page do groups := word groups i
    groups := word groups 65535
  IO.FS.writeBinFile "checked-groups.bin" groups
  let mut trees := ByteArray.empty
  for packet in W40BundlesKK.trees do
    for e in packet do
      trees := word (word trees (e%512)) ((e>>>9)%512)
      trees := word trees ((e>>>18)%KK)
      let z := e>>>(18+WW)
      trees := unTree (z.log2+1) z trees
      trees := word trees 65535
  IO.FS.writeBinFile "checked-trees.bin" trees
'''
def word(v):return struct.pack('<H',v)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('trees',type=Path)
    p.add_argument('lean',type=Path);p.add_argument('--k',type=int,default=128);a=p.parse_args();work=a.work.resolve();k=a.k
    assert k&(k-1)==0
    inp=work/f'Bundle{k}.lean';src=inp.read_text()
    decoder=(HERE.parent/'clustered/GroupDecoder.lean.in').read_text().split('private def gaps',1)[1].split('@@GROUPS@@',1)[0]
    driver=work/f'Readback{k}.lean';driver.write_text(src+'\nprivate def gaps'+decoder+DRIVER.replace('KK',str(k)).replace('WW',str((k-1).bit_length())))
    cmd=[str(a.lean.resolve()),'-j1','-s','131072','--run',driver.name];t=time.monotonic()
    r=subprocess.run(cmd,cwd=work,capture_output=True,text=True,check=True)
    expected=bytearray()
    for row in (work/f'g{k}.txt').read_text().splitlines():
        expected.extend(b''.join(word(int(v)) for v in row.split())+word(65535))
    gb=(work/'checked-groups.bin').read_bytes()
    assert gb==expected
    expected=bytearray();index=list(map(int,(work/f'i{k}.txt').read_text().split()))
    for group,ln in zip(index,a.trees.read_text().splitlines(),strict=True):
        u,v,_,_,*ts=ln.split();expected.extend(word(int(u[1:]))+word(int(v[1:]))+word(group))
        for x in map(int,ts):expected.extend(word(2*abs(x)+(x<0)))
        expected.extend(word(65535))
    tb=(work/'checked-trees.bin').read_bytes();assert tb==expected
    arc=HERE/f'Bundle{k}.lean.xz';arc.write_bytes(lzma.compress(src.encode()));assert lzma.decompress(arc.read_bytes())==inp.read_bytes()
    report=dict(scope='All shared ordinal lists, pair labels, group assignments, and signed trees decoded by Lean',
                group_count=k,pairs=len(index),command=cmd,version=subprocess.check_output([a.lean.resolve(),'--version'],text=True).strip(),
                exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=round(time.monotonic()-t,3),
                source_bytes=len(src.encode()),source_sha256=sha256(src.encode()).hexdigest(),archive_sha256=sha256(arc.read_bytes()).hexdigest(),
                group_bytes=len(gb),group_sha256=sha256(gb).hexdigest(),tree_bytes=len(tb),tree_sha256=sha256(tb).hexdigest())
    (HERE/f'Bundle{k}-readback.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)
if __name__=='__main__':main()
