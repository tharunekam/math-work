"""Write exact solver seeds and replay every positive placement cell by cell."""
import json
from pathlib import Path
p=Path(__file__).resolve().parent
first=json.loads((p.parent/'six-350-physical-boards.json').read_bytes())['boards']
for row in json.loads((p/'sequence-pairs-start.json').read_bytes()):
 data=[str(len(row['order1'])),' '.join(map(str,row['order1'])),' '.join(map(str,row['order2'])),' '.join(map(str,row['rotation']))]
 (p/f"seq-start-{row['owner']}.in").write_text('\n'.join(data)+'\n')
for r in json.loads((p/'ninety-nine-placements.json').read_bytes())['results']:
 sizes=[];used=set()
 assert first[r['inventory']]['mask']==r['firstMask']
 for side,tiles in [(350,first[r['inventory']]['tiles']),(470,r['tiles'])]:
  grid=bytearray(side*side)
  for k,x,y,w,h in tiles:
   assert k not in used and 1<=k<=100 and 0<=x<=side-w and 0<=y<=side-h
   assert min(w,h)==k and max(w,h)==k+1
   used.add(k)
   for j in range(y,y+h):
    pos=j*side+x;assert not any(grid[pos:pos+w]);grid[pos:pos+w]=bytes([1])*w
  sizes.append(sum(grid))
 assert used==set(range(1,101))-{r['holdout']} and sizes[0]==350**2 and sizes[1]==470**2-r['holdout']*(r['holdout']+1)
 print(r['inventory'],r['holdout'],sizes)
