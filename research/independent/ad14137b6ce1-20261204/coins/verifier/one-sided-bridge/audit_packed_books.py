"""Read generated Lean numerals and replay their packed-row semantics directly."""
from pathlib import Path
import re
from collections import Counter
base=Path(__file__).resolve().parent
def cap(d):
    return d if d<=2 else 2 if d<7 else 3 if d==7 else 4 if d<15 else 5 if d<19 else max(6,(d-1)//3)
def val(p,o,c,r):
    return (p>>(4*((2*o+c)*5+r)))&15
def fill(p,b,inc,o,lo,r):
    best=0
    for hi in (0,1):
        z=b+lo-2*hi
        if abs(z)>1:continue
        q=(-1 if o else 1)*z
        oldspare=max(0,r+int(q>0)-inc)
        if oldspare>=5:continue
        st=val(p,o,hi,oldspare)
        if st:best=max(best,min(15,st+q))
    return best
for merged,name in enumerate(('Unmerged','Merged')):
    src=(base/('OneSided'+name+'.lean')).read_text()
    layers={int(j):[int(x,16) for x in re.findall(r'0x[0-9a-f]+',nums)]
            for j,nums in re.findall(r'private def rows(\d+) : List ℕ := \[([^\]]*)\]',src)}
    assert set(layers)==set(range(1,19))
    assert len(layers[1])==1 and (layers[1][0]>>16)==(0x88000770008800009 if merged else 0x77000770000900009)
    slots=0
    for j,rows in layers.items():
        inc=cap(j+1)-cap(j)
        layer=layers[j+1 if j<18 else 16]
        for row in rows:
            p=row>>16
            assert any(fill(p,1,inc,o,0,0)>=8 for o in (0,1))
            for b in (0,1):
                q=layer[(row>>(8*b))&255]>>16
                for o in (0,1):
                    for lo in (0,1):
                        for r in range(5):
                            assert val(q,o,lo,r)<=fill(p,b,inc,o,lo,r)
                            slots+=1
    print(name,'rows',sum(map(len,layers.values())),'successor cells',slots)
