from pathlib import Path
import re
p=Path(__file__).resolve().parent
files=sorted(p.glob('CoreShell32Row[0-9][0-9][0-9].lean'))
for f in files:
    s=f.read_text()
    if 'def cells' not in s: continue
    split=s.index('def cells')
    head=s[:split]
    body=s[split:s.index('\nend A154258.CoreShell32')]
    data,body=body.split('\n\n',1)
    sections=body.split('\n\ntheorem ')
    leaves=[sections[0]]+['theorem '+t for t in sections[1:-1]]
    final='theorem '+sections[-1]
    suffix='\nend A154258.CoreShell32\n'
    row=f.stem
    meta=row+'Data'
    def save(name,x): (p/(name+'.lean')).write_text(x+suffix)
    save(meta,head+data+'\n')
    groups=[]
    for k in range(0,len(leaves),4):
        mod=row+'Part'+str(k//4)
        save(mod,head.replace('public import CoreShell32Intervals','public import '+meta)+'\n\n'.join(leaves[k:k+4])+'\n')
        groups.append(mod)
    save(row,head.replace('public import CoreShell32Intervals','\n'.join('public import '+m for m in groups))+final)
