"""Recheck the explicit 36 witnesses, including sufficient bounds for every lift."""
import json
from fractions import Fraction
from pathlib import Path
import hashlib

here=Path(__file__).resolve().parent
dep=here.parent/'resume-departure'
if not dep.is_dir():dep=here.parent/'coin/resume-departure'
def read(path):return json.loads(path.read_bytes())
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
source=here/'five-digit-survivors.json'
d=read(source)
prev=read(here/'four-digit-check.json')
record={row['s']:row for row in prev['records']}
assert d['remainingAtSpan15']==[] and sorted(map(int,d['certificates']))==record[15]['survivors']
assert len(d['certificates'])==36
assert record[16]['survivors'][:36]==record[15]['survivors'] and record[16]['survivors'][36]==35477
b=2**15
room4={int(j):Fraction(x) for j,x in read(here/'height4-tight-room.json')['room'].items()}
room5={int(j):Fraction(x) for j,x in read(dep/'height5_corridor.json')['room'].items()}
assert all(x<1 for j,x in room4.items() if j>=8) and all(x<1 for x in room5.values())
for u0,w in d['certificates'].items():
    u=int(u0);a=b+u;mask=w['candidate'][1:]
    assert w['candidate'][0]==a and len(mask)==5 and mask==sorted(set(mask),reverse=True)
    for i,p in enumerate(mask):
        assert p.bit_count()==1 and p<<(1+i)<=b
        partial=a+sum(mask[:i+1])
        assert a<=partial<a+u and 2*a-partial>b
        if i>=2:
            j=15-(p.bit_length()-1)
            assert j>={2:11,3:13,4:15}[i]
            h,q,dim,n,margin,price=w['stages'][i-2]
            assert (h,q,dim,n)==(1+i,p,j,partial)
            assert Fraction(margin)==Fraction(2*a-partial,b)>1>Fraction(price)
            if h==3: assert Fraction(price)==Fraction({11:166,12:149,13:141,14:129,15:122}[j],1000)
            else: assert Fraction(price)==(room4 if h==4 else room5)[j]
    other=w['competitor']
    assert b in other and all(c.bit_count()==1 and c<=b for c in other)
    assert sum(other)==a+sum(mask) and len(other)<=6
report={'status':'all previous 36 span-15 survivors have an explicit five-digit contradiction',
        'certificateSHA256':digest(source),'span15Tested':b//2,'span15Remaining':0,
        'normalizedOddLowerBound':35477,'span16PreviouslyUnresolved':record[16]['survivors'][36],
        'scope':'executable witnesses plus local mathematical lemmas; standard four-digit lift for prior witnesses',
        'leanChecked':False,'rootSolved':False}
(here/'five-digit-check.json').write_text(json.dumps(report,indent=2)+'\n')
print(report)
