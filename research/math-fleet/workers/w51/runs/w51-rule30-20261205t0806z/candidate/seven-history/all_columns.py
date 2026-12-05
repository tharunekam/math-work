"""Compute the first universal two-continuation deadline over the entire singleton row."""
from argparse import ArgumentParser
import json
import re
from pathlib import Path

parser = ArgumentParser()
parser.add_argument("--limit", type=int, default=3934)
parser.add_argument('--verify-banks', type=Path)
args = parser.parse_args()
limit = args.limit
offset = limit + 5
history = [0] * (2*limit + 12)
seen = [0] * 16384
positions = [[] for _ in range(16384)]
seconds = {}
previous = {}
row = 1
for t in range(limit+1):
    # Padding permits all of x, x+1, x+2 and x+3 to be read at both ends.
    padded = (row << 3).to_bytes((2*t+21)//8+1, 'little')
    jitter = 0
    for x in range(-t-3, t+2):
        j = x+t+3
        if j % 8 == 0:
            byte = j//8
            jitter = padded[byte] | (padded[byte+1]<<8)
        raw = jitter & 15
        jitter >>= 1
        key = offset+x
        w = history[key]
        if t >= 14:
            z = raw >> 1
            choices = positions[w]
            if t-14+x>=0 and len(choices)<2 and (not choices or choices[0][2]!=z):
                choices.append((t-14,t-14+x,z))
            mask = seen[w]
            if not mask & (1 << z):
                if mask and mask.bit_count() == 1:
                    seconds[w] = [t,x,z]
                    previous[w] = mask.bit_length()-1
                seen[w] = mask | (1 << z)
        history[key] = (w >> 1) | ((raw & 1) << 13)
    row = (row << 2) ^ ((row << 1) | row)
by_time = sorted((v[0], w, v[1], v[2]) for w,v in seconds.items())
assert len(seconds) == 16382 and [i for i,v in enumerate(seen) if v.bit_count() < 2] == [12,8204]
assert seen[12] == 1 << 5 and seen[8204] == 1 << 4
assert by_time[-1] == (3934,8198,504,2) and by_time[-2][0]<3934 and previous[8198] == 4
if args.verify_banks:
    raw = (args.verify_banks/'W51ThreeWitness.lean').read_text()
    payload = raw.split("private def bank : Nat → Nat\n",1)[1].split("  | _ => 0",1)[0]
    gold = {int(i):int(v,16) for i,v in re.findall(r"  \| ([0-9]+) => 0x([0-9a-f]+)",payload)}
    banks=[0]*64
    for w,entries in enumerate(positions):
        assert entries
        for b in (0,1):
            A,J,z = entries[b] if len(entries)>b else entries[0]
            code = A+(J<<12)+(z<<25)
            banks[w//256] |= code << (28*(2*(w%256)+b))
    assert gold == dict(enumerate(banks))
print(json.dumps({'examined':limit,'spatial_range':'all sites; beyond the padded light cone every observed bit is white',
    'ambiguous_drivers':len(seconds),'forcing_codes':[12,8204], 'first_complete_age':by_time[-1][0],
    'last_new_driver':8198,'last_witness':{'history_start':3920,'column':504,'triple':2},
    'runner_up_age':by_time[-2][0],'previously_available_triple':previous[8198]},sort_keys=True))
