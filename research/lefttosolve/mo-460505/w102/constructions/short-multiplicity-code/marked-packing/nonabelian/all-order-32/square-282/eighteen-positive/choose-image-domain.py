"""Select completed small-Gram systems by their exact typed maximum-host collection."""
from pathlib import Path
import argparse,json
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);p.add_argument('types',nargs='+');a=p.parse_args()
q=json.loads(Path('signed-subsystems.json').read_text());rows=iter(a.source.read_text().splitlines())
with a.output.open('w')as f:
 for s in rows:
  i,k,b,r,n,w,rad,dim=map(int,s.split());rest=[next(rows)for _ in range(b+r+rad)]
  tag='triple' if any(sum(x<5 for x in e)==3 for e in q[i]['blocks'])else str(b)
  if tag in a.types:print(s,*rest,sep='\n',file=f)
