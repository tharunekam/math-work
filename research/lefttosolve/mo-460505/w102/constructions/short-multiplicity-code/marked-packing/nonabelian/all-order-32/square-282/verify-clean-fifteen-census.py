from pathlib import Path
from collections import Counter
import hashlib,json,runpy
def main():
 orbit=json.loads(Path('original-board-orbits.json').read_text());rows=Path('canonical-exterior-all.receipt').read_text().splitlines()
 r=[list(map(int,s.split()))for s in rows];assert [v[0]for v in r]==[g[0]for g in orbit];blob=Path('canonical-exterior-all.tsv').read_bytes();last=0
 for src,nodes,leaves,n,off in r:
  block=blob[last:off].splitlines();assert len(block)==n and all(int(line.split()[0])==src for line in block);last=off
 assert last==len(blob)
 Q=runpy.run_path('quotient-sections.py');sym=Q['actions']();key=lambda row:Q['normalize'](row,sym)
 expected={key(s)for f in ['affine-input-final.tsv','checked-first-45-sections.tsv']for s in Path(f).read_text().splitlines()}
 got=Counter(key(s)for s in blob.decode().splitlines());assert expected==set(got)
 print('PASS fresh 1,661-representative census:',sum(v[1]for v in r),'nodes,',sum(v[2]for v in r),'leaves,',sum(v[3]for v in r),'retained H sections,',len(got),'affine orbits.')
 print('Physical orbit multiplicities:',sorted(got.values()))
 print('SHA-256',hashlib.sha256(blob).hexdigest(),hashlib.sha256(Path('canonical-exterior-all.receipt').read_bytes()).hexdigest())
if __name__=='__main__':main()
