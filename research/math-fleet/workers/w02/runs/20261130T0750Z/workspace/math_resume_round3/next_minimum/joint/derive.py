import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from color_w22_pentagons import instance,target
a,b,cs=instance()
all_masks=[]
for c in cs:
    n,e,marked=target(a,c)
    hosts={x:y for y,x in enumerate(marked)}
    masks=[0]*n
    for x,y in e:
        if y in hosts:masks[x]|=1<<hosts[y]
        if x in hosts:masks[y]|=1<<hosts[x]
    all_masks.append(sorted({m for i,m in enumerate(masks) if i not in hosts and m.bit_count()>=5}))
text=[' '.join(str(sum(1<<w for w in row)) for row in a)]
text+=[' '.join(map(str,[len(row),*row])) for row in all_masks]
(D/'necessary.txt').write_text('\n'.join(text)+'\n')
