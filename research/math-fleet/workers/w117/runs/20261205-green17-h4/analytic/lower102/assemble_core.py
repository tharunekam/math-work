"""Build a standalone ordinary-kernel file for the classification and all local red witnesses."""
from pathlib import Path
import sys
import json
mode=sys.argv[1]
names=['LowerRules','LowerPack','LowerClass','LowerLocal']
if mode=='all':
 names.extend(f'HalfCase{i:02}' for i in range(38))
 names.extend(f'ClassPart{i:02}' for i in range(17))
 names.extend(['NoSparse','EightLocal'])
else:
 names+=['HalfCase00','HalfCase05','ClassPart00']
s=['import Init','']
ranges={}
for n in names:
 v=[x for x in Path(n+'.lean').read_text().splitlines() if not x.startswith('import ')]
 ranges[n]=(len(s)+1,len(s)+len(v))
 s+=v+['']
Path(mode+'Local102.lean').write_text('\n'.join(s))
Path(mode+'-source-lines.json').write_text(json.dumps(ranges,indent=2)+'\n')
