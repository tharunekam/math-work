"""Independent full integer replay for the cheap dimension-fourteen height-five gate."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from independent_height5 import forbidden,four,g3,here,dep
s=14
B=1<<s
width=513
d=10496
shift=9840
price=Fraction(4,5)
assert forbidden(s,14,800,d)==d-1
# Enumerate all actual truncated residuals, every admissible center and each bin maximum.
E={x for x in range(3*B) if x//B+(x%B).bit_count()<=4}
start=shift-max(E)
stop=shift+width
peaks={}
cur=sum(x in E for x in range(shift-start,shift+width-start))
for c in range(start,stop):
    i=c//d
    peaks[i]=max(peaks.get(i,0),cur)
    cur+=(shift-c-1 in E)-(shift+width-c-1 in E)
assert sorted(peaks.values())==[2,47,47,131,257]
bound=sum(peaks.values())
assert bound==484<width
path=dep/'height5_corridor.json'
rooms=json.loads(path.read_bytes())['room']
cost=Fraction(width+14,B)
room14=cost+max(price,g3(13),four[14],Fraction(rooms['15']))
assert room14<1
rec={'dimension':s,'height':5,'width':width,'centerBinWidth':d,'shift':shift,
     'forbiddenPositiveDifferences':d-1,'totalResiduals':len(E),'sortedBinPeaks':sorted(peaks.values()),
     'coverageBound':bound,'charge':str(cost),'inheritedRoom15':rooms['15'],'room14':str(room14),
     'height5ReceiptSHA256':sha256(path.read_bytes()).hexdigest(),'leanChecked':False,'rootSolved':False}
(here/'height5-single14-replay.json').write_text(json.dumps(rec,indent=2)+'\n')
print(rec)
