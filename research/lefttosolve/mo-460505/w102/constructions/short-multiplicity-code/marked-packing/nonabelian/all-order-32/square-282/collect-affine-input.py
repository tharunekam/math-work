"""Collect distinct full H sections from complete scientific board receipts only."""
from pathlib import Path
import hashlib,json,runpy,sys
def data(dir=Path('.')):
 # This first file is the committed complete survivor set from source boards 0..590.
 yield from (dir/'completed-through-590.tsv').read_text().splitlines()
 for b in [591,1900,3200]:
  rec=dir/f'lane-{b}.receipt';rows=[s for s in rec.read_bytes().splitlines(keepends=True)if s.endswith(b'\n')]
  size=int(rows[-1].split()[4])if rows else 0
  yield from (dir/f'lane-{b}.tsv').read_bytes()[:size].decode().splitlines()
 for lane in range(3):
  for rec in sorted((dir/f'exterior-queue-{lane}').glob('batch-*.receipt')):
   ledger=[s for s in rec.read_bytes().splitlines(keepends=True)if s.endswith(b'\n')]
   size=int(ledger[-1].split()[4])if ledger else 0
   yield from rec.with_suffix('.tsv').read_bytes()[:size].decode().splitlines()
if __name__=='__main__':
 lib=runpy.run_path('quotient-sections.py');sym=lib['actions']()
 canon=lambda r:json.dumps(lib['normalize'](r,sym),separators=(',',':')).encode()
 def key(r):return hashlib.sha256(canon(r)).hexdigest()
 cold={key(r)for r in Path('checked-first-45-sections.tsv').read_text().splitlines()}
 allgroup={};counts={}
 for r in data():
  k=key(r);allgroup.setdefault(k,r);counts[k]=counts.get(k,0)+1
 left={k:r for k,r in allgroup.items()if k not in cold}
 name=Path(sys.argv[1]);name.write_text(''.join(r+'\n'for r in left.values()))
 print('total source rows',sum(counts.values()),'distinct sections',len(counts),'cold checked',len(cold),'fresh affine queue',len(left))
