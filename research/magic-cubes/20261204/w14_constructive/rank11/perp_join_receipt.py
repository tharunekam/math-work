"""Combine complete contiguous pivot ranges for the native moving-curve join."""
from pathlib import Path
import re,sys
h=Path(__file__).resolve().parent
N=19028
ranges=[(10000,11000),(11000,13700),(13700,16400),(16400,N)]
if 'pivots 10000 pairs ' not in (h/'perp_join_0_10000.log').read_text():raise SystemExit('prefix still active')
local=[];prefix=(h/'perp_join_0_10000.log').read_text();count=int(re.search(r'pivots 10000 pairs (\d+)',prefix)[1])
prefix_rows=[s for s in (h/'perp_join_0_10000.out').read_text().splitlines() if int(s.split()[0])<10000]
assert len(prefix_rows)==count
local.extend(prefix_rows);es=[(0,10000,10000*(N-1)*8,count)]
for a,b in ranges:
 tag=f'perp_join_{a}_{b}';log=(h/(tag+'.log')).read_text()
 m=re.search(r'completed range \[(\d+),(\d+)\) (\d+) independent pivots (\d+) signed transverse shifts (\d+) matched pairs',log)
 if not m:raise SystemExit('active range '+tag)
 lo,hi,nn,ntries,hits=map(int,m.groups());assert (lo,hi,nn,ntries)==(a,b,b-a,(b-a)*(N-1)*8)
 rows=(h/(tag+'.out')).read_text().splitlines();assert len(rows)==hits and all(a<=int(s.split()[0])<b for s in rows)
 local.extend(rows);es.append((a,b,ntries,hits))
(h/'perp_join_complete.out').write_text(''.join(s+'\n' for s in local))
print(*es,sep='\n');print('full pivots',N,'computed transverse shifts',sum(e[2] for e in es),'local matches',len(local))
