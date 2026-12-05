"""Independently reconstruct the seven-tick classification and all finite witness data."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re

p=ArgumentParser()
p.add_argument('--verify', type=Path, required=True, help='directory containing W51SevenCatalogue.lean')
args=p.parse_args()

def east(start, word, width):
    # Only cells in the shrinking physical cone are read.
    cells=[(start>>j)&1 for j in range(width+1)]
    for k in range(width):
        old=[(word>>k)&1]+cells
        cells=[old[j-1] ^ (old[j] or old[j+1]) for j in range(1,len(old)-1)]
    return cells[0]

def possibilities(n):
    forced=[]
    for word in range(1<<n):
        values={east(x,word,n) for x in range(1<<(n+1))}
        if len(values)==1:
            forced.append([word,values.pop()])
    return forced

short=[possibilities(n) for n in range(8)]
assert short==[[],[],[],[],[],[],[],[[6,1],[70,0]]]
rule30=lambda l,m,r: l ^ (m or r)
# Direct independent coordinate updates. The complete cone has width 2t+1.
bitrows=[[1]]
for t in range(580):
    p=[0,0]+bitrows[-1]+[0,0]
    bitrows.append([rule30(*p[i:i+3]) for i in range(len(p)-2)])
src=(args.verify/'W51SevenCatalogue.lean').read_text()
blocks=int(re.search(r'private def checkpoints : Nat := (0x[0-9a-f]+)',src)[1],16)
catalogue=int(re.search(r'private def pairs : Nat := (0x[0-9a-f]+)',src)[1],16)
for t in range(0,581,16):
    assert (blocks>>(1162*(t//16)))%(1<<1162)==sum(x<<j for j,x in enumerate(bitrows[t]))

for w in range(128):
    for z in (0,1):
        if [w,1-z] in short[-1]:
            continue
        v=(catalogue>>(20*(2*w+z)))%2**20
        A,J=divmod(v,1024)[1],v//1024
        c=J-A
        assert -12<=c<=12 and A+7<=580
        def at(t,c):
            j=t+c
            return bitrows[t][j] if 0<=j<len(bitrows[t]) else 0
        assert all(at(A+k,c)==(w>>k)&1 for k in range(7))
        assert at(A+7,c+1)==z

# The center-only deadline uses exact integer evolution, independent of the
# all-column finite cone and the native limb-wise search for the last pair.
seen={}; state=1; w=0
for t in range(101071):
    c=(state>>t)&3
    if t>=7:
        seen.setdefault((w,c>>1),t)
    w=(w>>1)|((c&1)<<6)
    state=(state<<2)^((state<<1)|state)
assert len(seen)==254 and seen[0,0]==101070
assert max(t for k,t in seen.items() if k!=(0,0))==71645
assert {k for k in ((w,z) for w in range(128) for z in (0,1)) if k not in seen}=={(6,0),(70,1)}
print(json.dumps({'allowed_pairs':254,'seven_tick_forced':[{'chronological':'0110000','east':1},
    {'chronological':'0110001','east':0}],'shorter_forcing_words':0,
    'singleton_within_twelve_columns':{'tested_words':128,'largest_ending_age':580,'checked_witnesses':254},
    'center_only':{'first_complete_age':101070,'next_largest_first_occurrence':71645,
                   'new_pair_at_completion':{'seven_bits':'0000000','eastern_bit':0}},
    'root_proved':False},indent=2))
