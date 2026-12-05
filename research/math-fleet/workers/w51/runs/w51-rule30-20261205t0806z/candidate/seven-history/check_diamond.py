"""Replay the full nine-reading center scan on a shrinking causal diamond."""
import json
from pathlib import Path
import re
import sys

folder=Path(sys.argv[1]).resolve()
prior=json.loads(Path(sys.argv[2]).read_bytes())
M=228499
LAST=456997
CHECKS={"Expand":(225280,226304),"Shrink":(230400,231424),"End":(456742,456998)}
times={n for pair in CHECKS.values() for n in pair}
saved={}
first=[None]*1024
history=seen=0
row=1
mask=0
queue=[0]*4
precursors=[0]*16
for t in range(LAST+2):
    if t in times:
        saved[t]=(row,history,seen)
    if t==LAST+1:
        break
    h=min(t,2*M-t)
    assert row.bit_length()<=2*h+1
    local=(row>>h)&31
    if t>=9:
        z=(local>>1)&1
        code=2*history+z
        seen|=1<<code
        if first[code] is None:
            first[code]=t
        if history==448:
            seed=queue[(t-3)%4]>>1
            precursors[seed]+=1
            assert bool(z)==(seed%4==0 and seed//4>0)
    queue[t%4]=local
    history=(history>>1)|((local&1)<<8)
    if t<M:
        row=(row<<2)^((row<<1)|row)
    else:
        if t==M:
            mask=(1<<(2*M+1))-1
        mask>>=2
        row=(row^((row>>1)|(row>>2)))&mask
assert first==prior["first_ages"]["9"] and sum(v is not None for v in first)==1002
assert max(v for v in first if v is not None)==LAST
for name,(a,b) in CHECKS.items():
    text=(folder/("W51DiamondTrial"+name+".lean")).read_text()
    blocks=re.findall(r"private def (?:first|last) : Sample := ⟨(0x[0-9a-f]+),(\d+),(0x[0-9a-f]+)⟩",text)
    assert [tuple(int(v,0) for v in values) for values in blocks]==[saved[a],saved[b]]
    assert f"theorem block : run {M} {b-a} {a} first=last := by decide +kernel" in text
assert sum(precursors)==900 and precursors[4]==precursors[8]==0 and precursors[12]==1
print(json.dumps({"midpoint":M,"final_processed_age":LAST,"coverage":seen.bit_count(),
    "all_first_ages_match":True,"trial_spans":CHECKS,"last_tag":897,
    "four_east_cells_at_three_black_start":precursors},sort_keys=True))
