"""Restore nine authenticated dependencies from the earlier 68-object kernel run."""
from pathlib import Path
import hashlib,io,json,sys,tarfile,zipfile,shutil
aux=Path(sys.argv[1]);out=Path(sys.argv[2]);receipt=Path(sys.argv[3]);out.mkdir(exist_ok=True);receipt.mkdir(exist_ok=True)
parts=aux/'kernel-receipts/strengthened-47517496483-parts';files=json.loads((parts/'manifest.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
chunks=[]
for r in files['parts']:
 b=(parts/r['path']).read_bytes();assert len(b)==r['bytes'] and sha(b)==r['sha256'];chunks.append(b)
data=b''.join(chunks);assert sha(data)=='9bf24db99e3e178f3ca08b90ddeb9cc77a921533ba023f3dc136f9ec5ea72c81'
z=zipfile.ZipFile(io.BytesIO(data));assert z.read('source-commit.txt').decode().strip()=='c044992628cb9b0408aaa5f5163aa7300f109ede'
base='KernelBridge ResidualCases SparseCore F6BitPropagation F6Geometry F6DecisionTree F6MaskedRows F6HintedRows F6OriginalModel'.split()
pick={n+e for n in base for e in ('.lean','.olean')};seen=set()
expect={n:h for f in ['sources.sha256','oleans.sha256'] for h,n in (ln.split() for ln in z.read(f).decode().splitlines())}
bundle=z.read('kernel-bundle.tar.gz');assert sha(bundle)=='1b27b353069ee921dfd6cee5ea7cfc16618db8c30c703d3836f29900eb6322b6'
with tarfile.open(fileobj=io.BytesIO(bundle),mode='r|gz') as t:
 for m in t:
  if m.name not in pick:continue
  b=t.extractfile(m).read();assert sha(b)==expect[m.name];(out/m.name).write_bytes(b);seen.add(m.name)
assert seen==pick
(receipt/'base-objects-and-sources.sha256').write_text(''.join(expect[n]+'  '+n+'\n' for n in sorted(pick)))
d=aux/'full-kernel-partition'
for loc in [d/'hard-five-blue/F6DeepHardBlue.lean', d/'F6AllTerminalUnits.lean',d/'hard-five-blue/F6OriginalDeepHardBlue.lean', d/'F6OriginalTerminalUnits.lean']:shutil.copyfile(loc,out/loc.name)
