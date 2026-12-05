"""Rebuild every eight-reading witness and check the exact seven-parent obstruction."""
from pathlib import Path
import json
import re
import sys

folder=Path(sys.argv[1]).resolve()
body=(folder/"W51CenterEightData.lean").read_text()
banks=[int(x,16) for x in re.findall(r"^  \| \d+ => 0x([0-9a-f]+)$",body,re.M)]
assert len(banks)==16
root=folder.parent
packed=int(re.search(r"def age \(i : Nat\) := \(0x([0-9a-f]+)",(root/"center-coverage/W51CoverageChain.lean").read_text())[1],16)
ages=[(packed>>(17*i))%131072 for i in range(126)]
assert ages==sorted(set(ages)) and ages[124:]==[101070,101071]
first=[None]*512
parent=None
new_children={}
row=1
history=0
for t in range(101073):
    cell=(row>>t)&7
    if t>=7 and history>>1==0 and (cell>>1)&1==0 and parent is None:
        parent=t
    if t>=8:
        tag=(history<<1)|((cell>>1)&1)
        if first[tag] is None:
            first[tag]=t
        if tag in (0,257) and tag not in new_children:
            assert previous_east_pair==0
            new_children[tag]=t
    previous_east_pair=cell>>1
    history=(history>>1)|(128*(cell&1))
    row=(row<<2)^((row<<1)|row)
expected_forbidden={2*w+1 for w in (6+128,12+128,13+128)}|{2*w for w in (6,12,13)}
absent={i for i,t in enumerate(first) if t is None}
assert absent==expected_forbidden
early=0
for tag,t in enumerate(first):
    if t is None:
        continue
    value=(banks[tag//32]>>(24*(tag%32)))%2**24
    start=value%131072
    anchor=value//131072
    assert start+8==t and ages[anchor]<=t-1
    assert anchor==max(i for i,a in enumerate(ages) if a<=t-1)
    early+=int(t<=3934)
assert len(absent)==6 and early==448
assert parent==101070 and new_children=={0:101071,257:101072}
print(json.dumps({"allowed":506,"early_existing_rows":early,"seven_checkpoint_witnesses":506-early,
    "first_seven_white_parent":parent,"white_diagonal_child":new_children[0],
    "black_diagonal_child":new_children[257],"sharp_deadline":max(t for t in first if t is not None)},sort_keys=True))
