"""Factor the row arithmetic out of each 16-row interval theorem, preserving source statements."""
import argparse
from pathlib import Path
import re
p=argparse.ArgumentParser()
p.add_argument('out',type=Path)
p.add_argument('--width',type=int,default=2)
a=p.parse_args()
d=a.out
if not 1<=a.width<=16:p.error('width must be in 1..16')
modules=(d/'modules.txt').read_text().splitlines()
for first in range(16,444,16):
    name='W243Result'+str(first);src=(d/(name+'.lean')).read_text()
    included=[]
    for start in range(first,min(first+16,444),a.width):
        mod=f'W243Check{start}';included.append(mod)
        s='import W243NumberedDB\nnamespace W243SingleVertex\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
        for i in range(start,min(start+a.width,first+16,444)):
            s+=f'theorem at{i} : rowOK singletonDB {i} = true := by decide\n'
        (d/(mod+'.lean')).write_text(s+'end W243SingleVertex\n')
    src=re.sub(r'^private theorem at[0-9]+.*\n','',src,flags=re.M)
    src=src.replace('import W243NumberedDB\n',''.join('import '+m+'\n' for m in included))
    (d/(name+'.lean')).write_text(src)
    idx=modules.index(name);modules[idx:idx]=included
(d/'modules.txt').write_text('\n'.join(modules)+'\n')
